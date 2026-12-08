use std::cell::UnsafeCell;
use std::sync::atomic::{AtomicUsize, Ordering, fence};

extern "C" {
    fn minirust_print(x: u64);
}

pub struct MyCell<T> {
    inner: UnsafeCell<T>,
}

impl<T: Copy> MyCell<T> {
    pub fn new(v: T) -> MyCell<T> {
        MyCell {
            inner: UnsafeCell::new(v),
        }
    }

    pub fn get(&self) -> T {
        unsafe { *self.inner.get() }
    }

    pub fn set(&self, v: T) {
        unsafe {
            *self.inner.get() = v;
        }
    }

    pub fn into_inner(self) -> T {
        self.inner.into_inner()
    }
}

pub fn cell_alias_test(x: &MyCell<u64>, y: &MyCell<u64>) -> u64 {
    x.set(10);
    y.set(20);
    x.get()
}

struct ArcInner<T> {
    count: AtomicUsize,
    data: T,
}

pub struct MyArc<T> {
    ptr: *mut ArcInner<T>,
}

impl<T> MyArc<T> {
    pub fn new(data: T) -> MyArc<T> {
        let boxed = Box::new(ArcInner {
            count: AtomicUsize::new(1),
            data,
        });
        MyArc {
            ptr: Box::into_raw(boxed),
        }
    }

    pub fn clone_arc(&self) -> MyArc<T> {
        unsafe {
            (*self.ptr).count.fetch_add(1, Ordering::Relaxed);
        }
        MyArc { ptr: self.ptr }
    }

    pub fn get_ref(&self) -> &T {
        unsafe { &(*self.ptr).data }
    }

    pub fn drop_arc(self) {
        let prev = unsafe { (*self.ptr).count.fetch_sub(1, Ordering::Release) };
        if prev == 1 {
            fence(Ordering::Acquire);
            unsafe {
                let _boxed = Box::from_raw(self.ptr);
            }
        }
    }
}

pub fn arc_client() -> u64 {
    let a1 = MyArc::new(42u64);
    let a2 = a1.clone_arc();
    let v = *a1.get_ref() + *a2.get_ref();
    a1.drop_arc();
    a2.drop_arc();
    v
}

fn main() {
    let c1 = MyCell::new(0u64);
    let same = cell_alias_test(&c1, &c1);
    let ca = MyCell::new(0u64);
    let cb = MyCell::new(0u64);
    let diff = cell_alias_test(&ca, &cb);
    let arc_val = arc_client();
    let total = same + diff + arc_val;
    unsafe {
        minirust_print(total);
    }
}
