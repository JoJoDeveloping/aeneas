use std::num::NonZeroU64;

extern "C" {
    fn minirust_print(x: u64);
}

pub fn array_sum<const N: usize>(arr: &[u64; N]) -> u64 {
    let mut i: usize = 0;
    let mut acc: u64 = 0;
    while i < N {
        acc = acc + arr[i];
        i = i + 1;
    }
    acc
}

pub fn first_of_two<T: Copy>(arr: [T; 2]) -> T {
    arr[0]
}

pub fn slice_sum(xs: &[u64]) -> u64 {
    let mut i: usize = 0;
    let mut acc: u64 = 0;
    let len = xs.len();
    while i < len {
        acc = acc + xs[i];
        i = i + 1;
    }
    acc
}

pub fn box_add(a: Box<u64>, b: Box<u64>) -> u64 {
    *a + *b
}

pub trait Eval {
    fn eval(&self) -> u64;
}

pub struct ConstVal(pub u64);
pub struct DoubleVal(pub u64);

impl Eval for ConstVal {
    fn eval(&self) -> u64 {
        self.0
    }
}

impl Eval for DoubleVal {
    fn eval(&self) -> u64 {
        self.0 + self.0
    }
}

pub fn eval_dyn(e: &dyn Eval) -> u64 {
    e.eval()
}

fn main() {
    let arr: [u64; 3] = [10, 20, 30];
    let s_arr = array_sum(&arr);
    let nz1 = NonZeroU64::new(7).unwrap();
    let nz2 = NonZeroU64::new(9).unwrap();
    let s_nz = first_of_two([nz1, nz2]).get();
    let xs: &[u64] = &arr;
    let s_slice = slice_sum(xs);
    let s_box = box_add(Box::new(3), Box::new(4));
    let c = ConstVal(5);
    let d = DoubleVal(6);
    let s_dyn = eval_dyn(&c) + eval_dyn(&d);
    let total = s_arr + s_nz + s_slice + s_box + s_dyn;
    unsafe {
        minirust_print(total);
    }
}
