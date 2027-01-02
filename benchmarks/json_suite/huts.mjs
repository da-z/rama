const huts = Array.from({ length: 200000 }, (_, i) => ({ id: i, name: `Hut number ${i}`, price: (i % 1000) / 4, open: i % 2 === 0, tags: ["sauna", "view"] }));
const text = JSON.stringify(huts);
const speed = (from, to) => Math.floor(text.length / 1000 / (to - from));
let [write, read] = [0, 0];
for (let i = 0; i < 5; i++) {
  const a = performance.now();
  const out = JSON.stringify(huts);
  const b = performance.now();
  const back = JSON.parse(text);
  const c = performance.now();
  if (out !== text || back.length !== huts.length) throw new Error("wrong");
  write = Math.max(write, speed(a, b));
  read = Math.max(read, speed(b, c));
}
console.log(`${text.length} ${write} - ${read}`);
