// node tests/wasm_run.mjs PROGRAM.wasm ..: runs each program with Node's WASI and prints its output and exit code as a line of JSON.
import { WASI } from 'node:wasi'
import { closeSync, mkdtempSync, openSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'

const folder = mkdtempSync(join(tmpdir(), 'rama_wasm_'))
for (const path of process.argv.slice(2)) {
  const name = join(folder, 'out'), out = openSync(name, 'w')
  const wasi = new WASI({ version: 'preview1', args: ['program'], env: { HOME: '/home/x' }, preopens: { '.': '.' }, returnOnExit: true, stdout: out, stderr: out })
  let code = null, trap = ''
  try { code = wasi.start(new WebAssembly.Instance(new WebAssembly.Module(readFileSync(path)), wasi.getImportObject())) ?? 0 } catch (e) { trap = e.message }
  closeSync(out)
  console.log(JSON.stringify({ code, trap, text: readFileSync(name, 'latin1') }))
}
rmSync(folder, { recursive: true })
