// Runs a Rama program in Cloudflare Workers and browsers: `export default worker(module)`. Each request starts the program
// anew, with its own memory, and `web.serve` answers it. The program sees WASI preview 1, where the request is a connection.

const text = new TextEncoder(), words = new TextDecoder()
const CONNECTION = 4, LISTENER = 3
const BAD_FILE = 8, NO_SUCH_CALL = 52, TRY_AGAIN = 6
const CAN_WAIT = typeof WebAssembly.Suspending === 'function'
const WAITS = ['poll_oneoff', 'ask'] // imports that may need time

class Exit { constructor(code) { this.code = code } }

/// The request as HTTP/1.1, which is what the program reads
async function written(request) {
  const url = new URL(request.url)
  const body = request.body ? new Uint8Array(await request.arrayBuffer()) : new Uint8Array(0)
  let head = `${request.method} ${url.pathname}${url.search} HTTP/1.1\r\nHost: ${url.host}\r\n`
  for (const [name, value] of request.headers) {
    if (!['host', 'content-length', 'transfer-encoding', 'connection', 'expect'].includes(name)) head += `${name}: ${value}\r\n`
  }
  if (body.length || !['GET', 'HEAD'].includes(request.method)) head += `Content-Length: ${body.length}\r\n`
  const start = text.encode(head + '\r\n')
  const all = new Uint8Array(start.length + body.length)
  all.set(start)
  all.set(body, start.length)
  return all
}

function joined(pieces) {
  if (pieces.length === 1) return pieces[0]
  const all = new Uint8Array(pieces.reduce((n, p) => n + p.length, 0))
  let at = 0
  for (const p of pieces) { all.set(p, at); at += p.length }
  return all
}

/// Turns what the program writes into a `Response`, as soon as its head is complete.
class Answer {
  constructor(method) {
    this.method = method
    this.left = new Uint8Array(0)
    this.ready = new Promise(done => { this.done = done })
  }

  write(bytes) {
    this.left = this.left.length ? joined([this.left, bytes]) : bytes
    if (!this.headers && !this.head()) return
    if (this.pieces) this.chunks()
  }

  head() {
    const b = this.left
    let end = 0
    while (end + 3 < b.length && !(b[end] === 13 && b[end + 1] === 10 && b[end + 2] === 13 && b[end + 3] === 10)) end++
    if (end + 3 >= b.length) return false
    const [first, ...lines] = words.decode(b.subarray(0, end)).split('\r\n')
    this.status = Number(first.split(' ')[1])
    this.headers = new Headers()
    for (const line of lines) {
      const colon = line.indexOf(':'), name = line.slice(0, colon).toLowerCase(), value = line.slice(colon + 1).trim()
      if (name === 'transfer-encoding') this.pieces = true
      else if (name !== 'connection' && name !== 'content-length') this.headers.append(name, value)
    }
    this.left = b.subarray(end + 4)
    if (this.pieces) {
      const { readable, writable } = new TransformStream()
      this.out = writable.getWriter()
      this.done(this.response(readable))
    }
    return true
  }

  /// Passes on complete pieces: a size in hexadecimal digits, a new line, the bytes, and a new line
  chunks() {
    for (;;) {
      const b = this.left, line = b.indexOf(10)
      if (line < 0) return
      const size = parseInt(words.decode(b.subarray(0, line)), 16)
      if (b.length < line + 3 + size) return
      if (size) this.out.write(b.slice(line + 1, line + 1 + size)).catch(() => { this.gone = true })
      this.left = b.subarray(line + 3 + size)
    }
  }

  response(body) {
    const empty = this.method === 'HEAD' || [101, 204, 205, 304].includes(this.status)
    return new Response(empty ? null : body, { status: this.status, headers: this.headers })
  }

  /// The program has ended
  end(problem) {
    if (this.out) { (problem ? this.out.abort(problem) : this.out.close()).catch(() => {}); return }
    if (this.headers && !problem) this.done(this.response(this.left))
    else this.done(new Response('The program stopped before it answered.\n', { status: 500 }))
  }
}

/// Starts the program with a request, or with none for a program without `web.serve`. `hosts` answers what the program asks.
async function run(module, { request, answer, args = ['app'], env = {}, ask, print = console.log, complain = console.error }) {
  let memory, rest = request ?? new Uint8Array(0), taken = !request, reply
  const view = () => new DataView(memory.buffer), bytes = (at, n) => new Uint8Array(memory.buffer, at, n)
  const lines = { 1: '', 2: '' }, say = { 1: print, 2: complain }
  const list = values => values.map(v => text.encode(v + '\0'))
  const settings = list(Object.entries(env).filter(([, v]) => typeof v === 'string').map(([k, v]) => `${k}=${v}`))
  const sizes = values => (count, all) => {
    view().setUint32(count, values.length, true)
    view().setUint32(all, values.reduce((n, v) => n + v.length, 0), true)
    return 0
  }
  const copy = values => (places, at) => {
    for (const v of values) { view().setUint32(places, at, true); bytes(at, v.length).set(v); places += 4; at += v.length }
    return 0
  }
  const parts = (at, n) => Array.from({ length: n }, (_, i) => bytes(view().getUint32(at + i * 8, true), view().getUint32(at + i * 8 + 4, true)))
  const calls = {
    args_sizes_get: sizes(list(args)), args_get: copy(list(args)),
    environ_sizes_get: sizes(settings), environ_get: copy(settings),
    clock_time_get(_clock, _precise, out) { view().setBigUint64(out, BigInt(Date.now()) * 1000000n, true); return 0 },
    random_get(out, n) { for (let i = 0; i < n; i += 65536) crypto.getRandomValues(bytes(out + i, Math.min(65536, n - i))); return 0 },
    proc_exit(code) { throw new Exit(code) },
    sock_accept(file, _how, out) {
      if (file !== LISTENER || taken) return TRY_AGAIN
      taken = true
      view().setUint32(out, CONNECTION, true)
      return 0
    },
    fd_read(file, at, n, out) {
      if (file !== CONNECTION && file !== 0) return BAD_FILE
      let sum = 0
      if (file === CONNECTION) for (const p of parts(at, n)) {
        const some = rest.subarray(0, p.length)
        p.set(some)
        rest = rest.subarray(some.length)
        sum += some.length
      }
      view().setUint32(out, sum, true)
      return 0
    },
    fd_write(file, at, n, out) {
      if (file !== CONNECTION && file !== 1 && file !== 2) return BAD_FILE
      const all = joined(parts(at, n)).slice()
      if (file === CONNECTION) { if (answer.gone) return 64; answer.write(all) } else {
        const whole = (lines[file] + words.decode(all)).split('\n')
        lines[file] = whole.pop()
        if (whole.length) say[file](whole.join('\n'))
      }
      view().setUint32(out, all.length, true)
      return 0
    },
    fd_close: () => 0,
    fd_prestat_get: () => BAD_FILE,
    poll_oneoff(asked, _events, _n, out) {
      const ms = Number(view().getBigUint64(asked + 24, true) / 1000000n)
      view().setUint32(out, 1, true)
      return ms > 0 ? new Promise(done => setTimeout(done, ms, 0)) : 0
    },
    // What only the host can do, such as `fetch`: a question in, and the size of the reply, which `take_reply` copies
    async ask(at, n) { reply = await ask(bytes(at, n).slice()); return reply.length },
    take_reply(to) { bytes(to, reply.length).set(reply); reply = undefined }
  }
  const imports = {}
  let waits = false
  for (const { module: from, name } of WebAssembly.Module.imports(module)) {
    const wait = CAN_WAIT && WAITS.includes(name)
    if (name === 'ask' && !wait) throw new Error('this program needs a host with JavaScript Promise Integration (JSPI)')
    waits ||= wait
    const call = calls[name] ?? (() => NO_SUCH_CALL)
    ;(imports[from] ??= {})[name] = wait ? new WebAssembly.Suspending(call) : call
  }
  let code = 0
  try {
    const { exports } = new WebAssembly.Instance(module, imports)
    memory = exports.memory
    await (waits ? WebAssembly.promising(exports._start)() : exports._start())
  } catch (e) {
    if (e instanceof Exit) code = e.code
    else { code = 134; complain(e.stack ?? String(e)) }
  }
  for (const file of [1, 2]) if (lines[file]) say[file](lines[file])
  return code
}

/// A value of D1 as text, the way SQLite writes it
const cell = v => v === null ? null : v instanceof Array ? words.decode(new Uint8Array(v)) : String(v)

/// Answers what a program asks: a line of JSON and bytes, and the same as the reply
const answers = env => async question => {
  const line = question.indexOf(10), q = JSON.parse(words.decode(question.subarray(0, line))), body = question.subarray(line + 1)
  const reply = (head, bytes = new Uint8Array(0)) => joined([text.encode(JSON.stringify(head) + '\n'), bytes])
  try {
    if ('fetch' in q) {
      const r = await fetch(q.fetch, { method: q.method, headers: q.headers, body: body.length ? body : undefined })
      return reply({ status: r.status, headers: [...r.headers] }, new Uint8Array(await r.arrayBuffer()))
    }
    const name = q.kv ?? q.d1, to = env[name]
    if (!to) return reply({ error: `this Worker has no binding ${name}; add it to wrangler.toml` })
    if ('get' in q) {
      const value = await to.get(q.get, 'arrayBuffer')
      return value === null ? reply({ found: 0 }) : reply({ found: 1 }, new Uint8Array(value))
    }
    if ('put' in q) { await to.put(q.put, body, q.seconds ? { expirationTtl: q.seconds } : {}); return reply({}) }
    if ('delete' in q) { await to.delete(q.delete); return reply({}) }
    if ('list' in q) {
      const keys = []
      for (let cursor; ;) {
        const page = await to.list({ prefix: q.list, cursor })
        for (const k of page.keys) keys.push(k.name)
        if (page.list_complete) return reply({ keys })
        cursor = page.cursor
      }
    }
    const made = q.run.map(s => to.prepare(s.sql).bind(...s.values))
    if (q.rows && made.length === 1) return reply({ rows: (await made[0].raw()).map(row => row.map(cell)) })
    const last = (await to.batch(made)).at(-1)
    return reply({ changes: last.meta.changes, rows: q.rows ? last.results.map(row => Object.values(row).map(cell)) : [] })
  } catch (e) { return reply({ error: e.message || String(e) }) }
}

export function worker(module) {
  return {
    async fetch(request, env, ctx) {
      const answer = new Answer(request.method)
      const ended = run(module, { request: await written(request), answer, env, ask: answers(env) }).then(code => answer.end(code && new Error(`exit code ${code}`)))
      ctx?.waitUntil(ended)
      return answer.ready
    }
  }
}

export { run }
