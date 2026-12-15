use std::cell::{Cell, UnsafeCell};
use std::ops::{Deref, DerefMut};
use std::sync::atomic::{AtomicU32, Ordering};
use std::sync::Arc;

extern "C" {
    fn minirust_print(x: u64);
}

#[repr(C)]
pub struct SpinMutex<T> {
    locked: AtomicU32,
    data: UnsafeCell<T>,
}

unsafe impl<T: Send> Sync for SpinMutex<T> {}

pub struct SpinMutexGuard<'a, T> {
    lock: &'a SpinMutex<T>,
}

#[inline(never)]
fn try_acquire_lock(lk: &AtomicU32) -> u32 {
    match lk.compare_exchange(0, 1, Ordering::Acquire, Ordering::Relaxed) {
        Ok(_) => 0,
        Err(_) => 1,
    }
}

#[inline(never)]
fn release_lock(lk: &AtomicU32) {
    lk.store(0, Ordering::Release);
}

impl<T> SpinMutex<T> {
    pub const fn new(val: T) -> Self {
        SpinMutex {
            locked: AtomicU32::new(0),
            data: UnsafeCell::new(val),
        }
    }

    pub fn lock(&self) -> SpinMutexGuard<'_, T> {
        loop {
            if try_acquire_lock(&self.locked) == 0 {
                return SpinMutexGuard { lock: self };
            }
            core::hint::spin_loop();
        }
    }

    pub fn into_inner(self) -> T {
        self.data.into_inner()
    }
}

impl<'a, T> Deref for SpinMutexGuard<'a, T> {
    type Target = T;
    fn deref(&self) -> &T {
        unsafe { &*self.lock.data.get() }
    }
}

impl<'a, T> DerefMut for SpinMutexGuard<'a, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.lock.data.get() }
    }
}

impl<'a, T> Drop for SpinMutexGuard<'a, T> {
    fn drop(&mut self) {
        release_lock(&self.lock.locked);
    }
}

static LOCK: SpinMutex<u64> = SpinMutex::new(10);

pub fn cell_alias_sum(x: &Cell<u64>, y: &Cell<u64>) -> u64 {
    x.set(15);
    y.set(27);
    x.get()
}

pub fn arc_pure_sum() -> u64 {
    let a1 = Arc::new(20u64);
    let a2 = Arc::clone(&a1);
    *a1 + *a2
}

pub fn mutex_bump_static() -> u64 {
    let mut g = LOCK.lock();
    *g = *g + 5;
    *g
}

pub fn mutex_local_into_inner() -> u64 {
    let m = SpinMutex::new(30u64);
    m.into_inner()
}

pub fn main() {
    let c = Cell::new(0u64);
    let s_alias = cell_alias_sum(&c, &c);

    let ca = Cell::new(1u64);
    let cb = Cell::new(2u64);
    let s_disj = cell_alias_sum(&ca, &cb);

    let s_arc = arc_pure_sum();
    let s_mtx1 = mutex_bump_static();
    let s_mtx2 = mutex_local_into_inner();

    // 27 + 15 + 40 + 15 + 30 = 127
    let total = s_alias + s_disj + s_arc + s_mtx1 + s_mtx2;
    unsafe {
        minirust_print(total);
    }
}
