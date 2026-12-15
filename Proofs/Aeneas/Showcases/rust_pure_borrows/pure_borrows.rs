extern "C" {
    fn minirust_print(x: u64);
}

pub fn opt_mut_sum_zero(mut o: Option<&mut u64>) -> u64 {
    let mut acc: u64 = 0;
    loop {
        match o {
            None => break,
            Some(r) => {
                acc = acc + *r;
                *r = 0;
                o = None;
            }
        }
    }
    acc
}

pub fn relay_2hop<'a, 'b, 'c>(
    x: &'a mut u64,
    _b: &'b u64,
    _c: &'c u64,
) -> &'c mut u64
where
    'a: 'b,
    'b: 'c,
{
    &mut *x
}

#[allow(unused_assignments)]
pub fn overwrite_anon_bump(x: &mut u64, y: &mut u64) -> u64 {
    let mut r = x;
    r = y;
    *r = *r + 1;
    *r
}

pub fn main() {
    let mut a: u64 = 10;
    let s1 = opt_mut_sum_zero(Some(&mut a));
    let s0 = opt_mut_sum_zero(None);

    let mut x: u64 = 20;
    let b: u64 = 1;
    let c: u64 = 2;
    {
        let r = relay_2hop(&mut x, &b, &c);
        *r = *r + 5;
    }

    let mut u: u64 = 100;
    let mut v: u64 = 8;
    let bumped = overwrite_anon_bump(&mut u, &mut v);

    // 10 + 0 + 0 + 25 + 9 + 9 = 53
    let total = s1 + a + s0 + x + bumped + v;
    unsafe {
        minirust_print(total);
    }
}
