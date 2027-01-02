use serde::{Deserialize, Serialize};
use std::time::{Duration, Instant};

#[derive(Serialize, Deserialize)]
struct Hut { id: i64, name: String, price: f64, open: bool, tags: Vec<String> }

fn speed(size: usize, time: Duration) -> i64 { (size as f64 / 1e6 / time.as_secs_f64()) as i64 }

fn main() {
    let huts: Vec<Hut> = (0..200000).map(|i| Hut { id: i, name: format!("Hut number {i}"), price: (i % 1000) as f64 / 4.0, open: i % 2 == 0, tags: vec!["sauna".into(), "view".into()] }).collect();
    let text = serde_json::to_string(&huts).unwrap();
    let (mut write, mut read, mut parse) = (0, 0, 0);
    for _ in 0..5 {
        let a = Instant::now();
        let out = serde_json::to_string(&huts).unwrap();
        let b = Instant::now();
        let back: Vec<Hut> = serde_json::from_str(&text).unwrap();
        let c = Instant::now();
        let doc: serde_json::Value = serde_json::from_str(&text).unwrap();
        let d = Instant::now();
        assert!(out == text && back.len() == huts.len() && doc.as_array().unwrap().len() == huts.len());
        write = write.max(speed(text.len(), b - a));
        read = read.max(speed(text.len(), c - b));
        parse = parse.max(speed(text.len(), d - c));
    }
    println!("{} {write} {read} {parse}", text.len());
}
