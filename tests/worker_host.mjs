// node --experimental-wasm-jspi tests/worker_host.mjs APP.wasm: asks tests/worker_app.rama as Cloudflare Workers would, with
// stand-ins for KV and D1, and ends with an error when an answer is wrong.
import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { DatabaseSync } from 'node:sqlite'

const source = readFileSync(new URL('../std/os/worker.js', import.meta.url))
const { worker } = await import('data:text/javascript;base64,' + source.toString('base64'))

class Kv {
  all = new Map()
  async get(key) { return this.all.get(key)?.buffer ?? null }
  async put(key, value) { this.all.set(key, value.slice()) }
  async delete(key) { this.all.delete(key) }
  // one key per page, so that the next page is asked for
  async list({ prefix, cursor = 0 }) {
    const keys = [...this.all.keys()].filter(k => k.startsWith(prefix)).sort()
    return { keys: keys.slice(cursor, cursor + 1).map(name => ({ name })), list_complete: cursor + 1 >= keys.length, cursor: cursor + 1 }
  }
}

class D1 {
  db = new DatabaseSync(':memory:')
  prepare(sql) {
    const db = this.db
    return { bind: (...values) => ({
      async raw() { const s = db.prepare(sql); s.setReturnArrays(true); return s.all(...values) },
      go() {
        const s = db.prepare(sql)
        if (s.columns().length) return { results: s.all(...values), meta: { changes: 0 } }
        return { results: [], meta: { changes: Number(s.run(...values).changes) } }
      }
    }) }
  }
  async batch(all) {
    this.db.exec('BEGIN')
    try { const out = all.map(s => s.go()); this.db.exec('COMMIT'); return out } catch (e) { this.db.exec('ROLLBACK'); throw e }
  }
}

const other = createServer((_, r) => { r.statusCode = 418; r.end('from outside') }).listen(0, '127.0.0.1')
await new Promise(done => other.once('listening', done))
const DB = new D1()
DB.db.exec("CREATE TABLE hut (id INTEGER PRIMARY KEY, name TEXT NOT NULL, price REAL NOT NULL); INSERT INTO hut VALUES (1, 'Zermatt', 42.5)")
const env = { DB, VISITS: new Kv(), OTHER: `http://127.0.0.1:${other.address().port}` }
const app = worker(new WebAssembly.Module(readFileSync(process.argv[2])))
const ask = async (path, method = 'GET', body) => {
  const r = await app.fetch(new Request('http://huts.test' + path, { method, body }), env, { waitUntil() {} })
  return [r.status, await r.text()]
}
const said = []
console.error = text => said.push(text)
console.log = () => {}

assert.deepEqual(await ask('/huts'), [200, '[{"id":1,"name":"Zermatt","price":42.5}]'])
assert.deepEqual(await ask('/huts', 'POST', '{"name":"O\'Neil \\"ü\\"; --","price":3}'), [201, '[{"id":2,"name":"O\'Neil \\"ü\\"; --","price":3.0}]'])
assert.equal((await ask('/huts', 'POST', '{"name":5}'))[0], 400)
assert.deepEqual((await ask('/huts', 'POST', '{"name":"x","price":1e999}'))[0], 400)
assert.deepEqual(await ask('/huts'), [200, '[{"id":1,"name":"Zermatt","price":43.5},{"id":2,"name":"O\'Neil \\"ü\\"; --","price":3.0}]'], 'a block that fails changes nothing')
assert.match((await ask('/large'))[1], /without changing it/)
assert.deepEqual([await ask('/visits'), await ask('/visits')], [[200, 'visit 1'], [200, 'visit 2']])
assert.deepEqual(await ask('/keys'), [200, 'b/1 b/2 zwei ü, there is nothing under the key all'])
assert.match((await ask('/none'))[1], /no binding NOTHING/)
assert.deepEqual(await ask('/page'), [200, '418 from outside'])
assert.deepEqual(await ask('/events'), [200, 'data: 0\n\ndata: 1\n\ndata: 2\n\n'])
assert.deepEqual(said, [])
assert.equal((await ask('/crash'))[0], 500)
assert.match(said.join(), /index 6 is outside of the list/)
assert.deepEqual(await ask('/nope'), [404, '{"error":"not found"}'])
const start = performance.now()
for (const a of await Promise.all(Array.from({ length: 40 }, () => ask('/slow')))) assert.deepEqual(a, [200, 'slept'])
assert.ok(performance.now() - start < 4000, 'requests wait one after the other')
other.close()
process.stdout.write('worker ok\n')
