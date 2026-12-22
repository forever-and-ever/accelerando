fn fill(payload: &mut [u8], family: &str, _: usize, offset: usize) -> Vec<i32> {
    payload.copy_from_slice(source(family));
    let mut offsets = vec![offset as i32];
    // Keep the original byte stream, including line endings and a final partial row.
    let mut end = offset;
    for row in payload.split_inclusive(|&b| b == b'\n') {
        end += row.len();
        offsets.push(i32::try_from(end).unwrap());
    }
    offsets
}
