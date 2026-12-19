#[path = "scan.rs"]
mod scan;

fn format_escaped_str<W: ?Sized + io::Write, F: ?Sized + Formatter>(
    writer: &mut W,
    formatter: &mut F,
    value: &str,
) -> io::Result<()> {
    let Some(native) = scan::Native::get() else {
        return stock_string(writer, formatter, value);
    };
    tri!(formatter.begin_string(writer));
    tri!(contents(native, writer, formatter, value));
    formatter.end_string(writer)
}

fn format_escaped_str_contents<W: ?Sized + io::Write, F: ?Sized + Formatter>(
    writer: &mut W,
    formatter: &mut F,
    value: &str,
) -> io::Result<()> {
    match scan::Native::get() {
        Some(native) => contents(native, writer, formatter, value),
        None => stock_contents(writer, formatter, value),
    }
}

#[inline(always)]
fn contents<W: ?Sized + io::Write, F: ?Sized + Formatter>(
    native: scan::Native,
    writer: &mut W,
    formatter: &mut F,
    value: &str,
) -> io::Result<()> {
    if value.is_empty() {
        return Ok(());
    }
    let i = native.first_escape(value.as_bytes());
    if i == value.len() {
        return formatter.write_string_fragment(writer, value);
    }
    // An early escape selects the scalar loop for the rest of this string.
    if i < 8 {
        runs::<false, _, _>(native, writer, formatter, value, i)
    } else {
        runs::<true, _, _>(native, writer, formatter, value, i)
    }
}

#[inline(always)]
fn literal<const WIDE: bool, W: ?Sized + io::Write, F: ?Sized + Formatter>(
    writer: &mut W,
    formatter: &mut F,
    value: &str,
) -> io::Result<()> {
    if WIDE || value.len() == 1 {
        formatter.write_string_fragment(writer, value)
    } else {
        variable(writer, formatter, value)
    }
}

// Keep variable-length copies out of the dense loop's single-byte path.
#[inline(never)]
fn variable<W: ?Sized + io::Write, F: ?Sized + Formatter>(
    writer: &mut W,
    formatter: &mut F,
    value: &str,
) -> io::Result<()> {
    formatter.write_string_fragment(writer, value)
}
