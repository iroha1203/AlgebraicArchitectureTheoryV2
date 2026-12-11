pub fn inc(bal: i64, open: bool, d: i64) -> i64 {
    if open && d >= 1 { bal + d } else { bal }
}
