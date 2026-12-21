//! Generated types from the opentelemetry-proto crate, without transport code.
macro_rules! schema {
    ($module:ident, $name:literal) => {
        pub mod $module {
            pub mod v1 {
                include!(concat!(
                    env!("OTLP_TYPES"),
                    "/opentelemetry.proto.",
                    $name,
                    ".v1.rs"
                ));
            }
        }
    };
}

schema!(resource, "resource");
schema!(common, "common");
schema!(logs, "logs");
pub mod collector {
    schema!(logs, "collector.logs");
}
pub use collector::logs::v1::ExportLogsServiceRequest as Request;
