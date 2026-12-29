use vergen::{Build, Emitter};

fn main() {
    let build = Build::builder().build_timestamp(true).build();
    Emitter::default()
        .add_instructions(&build)
        .unwrap()
        .emit()
        .unwrap();
}
