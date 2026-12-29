use vergen::{Build, Emitter};

fn main() {
    println!("cargo::rustc-check-cfg=cfg(grmtools_extra_checks)");
    let build = Build::builder().build_timestamp(true).build();
    Emitter::default()
        .add_instructions(&build)
        .unwrap()
        .emit()
        .unwrap();
}
