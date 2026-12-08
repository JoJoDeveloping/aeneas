extern "C" {
    fn minirust_print(x: u64);
}

pub fn gcd(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn main() {
    let g = gcd(48, 18);
    unsafe {
        minirust_print(g);
    }
}
