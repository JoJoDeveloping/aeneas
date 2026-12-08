extern "C" {
    fn minirust_print(x: u64);
}

pub struct Pair<T> {
    pub fst: T,
    pub snd: T,
}

pub enum Maybe<T> {
    Nothing,
    Just(T),
}

pub fn swap_u64(a: &mut u64, b: &mut u64) {
    let tmp = *a;
    *a = *b;
    *b = tmp;
}

pub fn swap_pair_by_val<T>(p: Pair<T>) -> Pair<T> {
    Pair {
        fst: p.snd,
        snd: p.fst,
    }
}

pub fn swap_pair<T: Copy>(p: &mut Pair<T>) {
    let tmp = p.fst;
    p.fst = p.snd;
    p.snd = tmp;
}

pub fn choose_mut<'a>(cond: bool, x: &'a mut u64, y: &'a mut u64) -> &'a mut u64 {
    if cond {
        x
    } else {
        y
    }
}

pub fn inc_chosen(cond: bool, x: &mut u64, y: &mut u64) {
    let r = choose_mut(cond, x, y);
    *r = *r + 1;
}

pub fn mut_reborrow_loop(mut x: u64, mut steps: u64) -> u64 {
    let mut p = &mut x;
    while steps != 0 {
        p = &mut *p;
        *p = *p + 1;
        steps = steps - 1;
    }
    x
}

pub fn unwrap_or(m: Maybe<u64>, default: u64) -> u64 {
    match m {
        Maybe::Nothing => default,
        Maybe::Just(v) => v,
    }
}

pub fn split_shared_sum(p: &Pair<u64>) -> u64 {
    let rf = &p.fst;
    let rs = &p.snd;
    *rf + *rs
}

fn main() {
    let mut a: u64 = 10;
    let mut b: u64 = 20;
    swap_u64(&mut a, &mut b);
    inc_chosen(true, &mut a, &mut b);
    let mut p = Pair { fst: a, snd: b };
    swap_pair(&mut p);
    let s1 = split_shared_sum(&p);
    let s2 = mut_reborrow_loop(0, 5);
    let s3 = unwrap_or(Maybe::Just(6), 0);
    let total = s1 + s2 + s3;
    unsafe {
        minirust_print(total);
    }
}
