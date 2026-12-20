use serde_json::Value;
use std::io::Write;
use std::process::{Command, Output, Stdio};

type Result = std::result::Result<(), Box<dyn std::error::Error>>;

fn run(request: &str) -> std::io::Result<Output> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_tyca"))
        .arg("-")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or_else(|| std::io::Error::other("stdin"))?
        .write_all(request.as_bytes())?;
    child.wait_with_output()
}

#[test]
fn result_is_paired_with_the_actual_request() -> Result {
    for s in [
        include_str!("../../../examples/panel.json"),
        include_str!("../../../examples/infer.json"),
        include_str!("../../../examples/refit.json"),
    ] {
        let output = run(s)?;
        assert!(output.status.success());
        let reply: Value = serde_json::from_slice(&output.stdout)?;
        assert_eq!(reply["request"], serde_json::from_str::<Value>(s)?);
        assert_eq!(reply["request"]["op"], reply["report"]["op"]);
    }
    Ok(())
}

#[test]
fn unknown_fields_and_trailing_data_fail_without_a_report() -> Result {
    let sample = include_str!("../../../examples/panel.json");
    for bad in [
        sample.replace("\"budget\"", "\"guess\":1,\"budget\""),
        sample.replace("\"eligible\"", "\"whole\""),
        sample.to_string() + "{}",
        sample.replace("\"!\"", "null"),
        sample.replace("10000", "0"),
    ] {
        let output = run(&bad)?;
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(!output.stderr.is_empty());
    }
    Ok(())
}
