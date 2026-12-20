use std::env;
use std::fs::File;
use std::io::{self, Read, Write};
use std::process::ExitCode;
use thiserror::Error;
use tyca::{Record, RecordError, MAX_BYTES};

const USAGE: &str = "Usage: tyca [--check|--binary|--retain-input] [FILE|-]
Read a JSON request or replay a saved record with --check.
Use --retain-input to embed the original request for scripts/tyca-verified.
Use --binary for a compact rule/outcome stream. Output is one raw decision byte.
Operations: import_csv, inspect, score, search, cover, fit, audit, infer, refit, certify, extend, register, design, history,
            mv, mv_search, recode, fuzzy, fuzzy_search.";

#[derive(Debug, Error)]
enum CliError {
    #[error("{USAGE}")]
    Usage,
    #[error("saved record exceeds 128 MiB")]
    TooLarge,
    #[error(transparent)]
    Io(#[from] io::Error),
    #[error(transparent)]
    Json(#[from] serde_json::Error),
    #[error(transparent)]
    Record(#[from] RecordError),
}

fn execute() -> Result<(), CliError> {
    let mut args = env::args_os().skip(1).peekable();
    let replay = args.peek().is_some_and(|s| s == "--check");
    let binary = args.peek().is_some_and(|s| s == "--binary");
    let retain = args.peek().is_some_and(|s| s == "--retain-input");
    if replay || binary || retain {
        args.next();
    }
    let path = args.next();
    if args.next().is_some() {
        return Err(CliError::Usage);
    }
    let input: Box<dyn Read> = match path {
        Some(p) if p == "--help" || p == "-h" => {
            writeln!(io::stdout().lock(), "{USAGE}")?;
            return Ok(());
        }
        Some(p) if p != "-" => Box::new(File::open(p)?),
        _ => Box::new(io::stdin().lock()),
    };
    let limit = if replay { 128 * 1024 * 1024 } else { MAX_BYTES };
    let mut buf = Vec::new();
    input.take(limit as u64 + 1).read_to_end(&mut buf)?;
    let mut out = io::BufWriter::new(io::stdout().lock());
    if binary {
        if buf.len() > MAX_BYTES {
            return Err(RecordError::TooLarge.into());
        }
        out.write_all(&[tyca::decide_bytes(&buf)])?;
    } else if replay {
        if buf.len() > limit {
            return Err(CliError::TooLarge);
        }
        Record::replay(&buf)?;
        writeln!(out, "Replay matched the recorded answer.")?;
    } else if retain {
        out.write_all(&Record::retaining_input(&buf)?)?;
        writeln!(out)?;
    } else {
        let record = Record::run(&buf)?;
        serde_json::to_writer(&mut out, &record)?;
        writeln!(out)?;
    }
    out.flush()?;
    Ok(())
}

fn main() -> ExitCode {
    match execute() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            let _ = writeln!(io::stderr().lock(), "tyca: {err}");
            ExitCode::FAILURE
        }
    }
}
