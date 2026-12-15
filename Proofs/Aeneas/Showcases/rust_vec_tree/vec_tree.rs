extern "C" {
    fn minirust_print(x: u64);
}

pub struct Node {
    pub val: u64,
    pub children: Vec<Node>,
}

pub fn sum_tree(n: &Node) -> u64 {
    let mut acc = n.val;
    let mut i: usize = 0;
    let len = n.children.len();
    while i < len {
        acc = acc + sum_tree(&n.children[i]);
        i = i + 1;
    }
    acc
}

pub fn build_vec_u64() -> u64 {
    let mut v: Vec<u64> = Vec::new();
    v.push(10);
    v.push(20);
    v.push(30);
    let popped = match v.pop() {
        Some(x) => x,
        None => 0,
    };
    v[0] = v[0] + popped;
    v[0] + v[1]
}

pub fn vec_zst_count() -> usize {
    let mut zv: Vec<()> = Vec::new();
    zv.push(());
    zv.push(());
    zv.len()
}

pub fn box_move_shallow() -> u64 {
    let b = Box::new(Node {
        val: 7,
        children: Vec::new(),
    });
    (*b).val + sum_tree(&*b)
}

pub fn main() {
    let mut kids: Vec<Node> = Vec::new();
    kids.push(Node {
        val: 11,
        children: Vec::new(),
    });
    kids.push(Node {
        val: 19,
        children: Vec::new(),
    });
    let root = Node {
        val: 5,
        children: kids,
    };

    let s_tree = sum_tree(&root);
    let s_vec = build_vec_u64();
    let s_zst = vec_zst_count() as u64;
    let s_box = box_move_shallow();

    // 35 + 60 + 2 + 14 = 111
    let total = s_tree + s_vec + s_zst + s_box;
    unsafe {
        minirust_print(total);
    }
}
