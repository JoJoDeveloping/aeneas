extern "C" {
    fn minirust_print(x: u64);
}

pub fn id_poly<T>(x: T) -> T {
    x
}

pub fn apply_id_twice<T>(x: T) -> T {
    id_poly(id_poly(x))
}

pub fn swap_pair_poly<T, U>(p: (T, U)) -> (U, T) {
    (p.1, p.0)
}

pub fn use_apply_id_mut<'a>(r: &'a mut u64) -> &'a mut u64 {
    apply_id_twice(r)
}

pub fn use_swap_pair_repeated<'a>(
    p: ((&'a mut u64, &'a mut u64), &'a u64),
) -> (&'a u64, (&'a mut u64, &'a mut u64)) {
    swap_pair_poly(p)
}

pub fn use_swap_pair_nested<'a, 'b>(
    r: &'a mut &'b mut u64,
    k: u64,
) -> (u64, &'a mut &'b mut u64)
where
    'b: 'a,
{
    swap_pair_poly((r, k))
}

pub fn swap_shr_lift<'x, 'y, 'b>(x: &'x mut &'b u64, y: &'y mut &'b u64) {
    core::mem::swap(x, y);
}

pub fn swap_mut_nested<'x, 'y, 'b>(x: &'x mut &'b mut u64, y: &'y mut &'b mut u64) {
    core::mem::swap(x, y);
}

pub fn main() {
    // 1. Mode-1 apply_id_twice::<u64>: r1 = 7
    let r1 = apply_id_twice(7u64);

    // 2. Mode-2 apply_id_twice::<&'a mut u64>: a becomes 13
    let mut a: u64 = 10;
    {
        let ra = use_apply_id_mut(&mut a);
        *ra = *ra + 3;
    }

    // 3. Mode-2 repeated-lifetime swap_pair_poly::<(&'a mut u64, &'a mut u64), &'a u64>:
    //    v_sh = 6, p1 = 14, p2 = 25
    let mut p1: u64 = 4;
    let mut p2: u64 = 5;
    let sh: u64 = 6;
    let v_sh: u64;
    {
        let (r_sh, (rp1, rp2)) = use_swap_pair_repeated(((&mut p1, &mut p2), &sh));
        v_sh = *r_sh;
        *rp1 = *rp1 + 10;
        *rp2 = *rp2 + 20;
    }

    // 4. Mode-2 2-tier nested swap_pair_poly::<&'a mut &'b mut u64, u64>:
    //    k_out = 9, n_val becomes 17
    let mut n_val: u64 = 12;
    let k_out: u64;
    {
        let mut r_inner: &mut u64 = &mut n_val;
        let (ko, r_outer) = use_swap_pair_nested(&mut r_inner, 9u64);
        k_out = ko;
        **r_outer = **r_outer + 5;
    }

    // 5. Mode-2 core::mem::swap::<&'b u64>: s1_after = 40
    let s_a: u64 = 30;
    let s_b: u64 = 40;
    let mut rs1: &u64 = &s_a;
    let mut rs2: &u64 = &s_b;
    swap_shr_lift(&mut rs1, &mut rs2);
    let s1_after = *rs1;

    // 6. Mode-2 core::mem::swap::<&'b mut u64>: m_b becomes 51, m_a stays 11
    let mut m_a: u64 = 11;
    let mut m_b: u64 = 50;
    {
        let mut rm1: &mut u64 = &mut m_a;
        let mut rm2: &mut u64 = &mut m_b;
        swap_mut_nested(&mut rm1, &mut rm2);
        *rm1 = *rm1 + 1;
    }

    // 7. Mode-1 core::mem::swap::<u64>: w_a becomes 8
    let mut w_a: u64 = 2;
    let mut w_b: u64 = 8;
    core::mem::swap(&mut w_a, &mut w_b);

    // 7 + 13 + 6 + 14 + 25 + 9 + 17 + 40 + 51 + 8 = 190
    let total = r1 + a + v_sh + p1 + p2 + k_out + n_val + s1_after + m_b + w_a;
    unsafe {
        minirust_print(total);
    }
}
