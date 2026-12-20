//! Thin Python boundary. Both entry points call the same library as the CLI.
use pyo3::{exceptions::PyValueError, prelude::*};
use tyca::Record;

#[pyfunction]
fn execute(data: &[u8]) -> PyResult<String> {
    let answer = Record::run(data).map_err(|e| PyValueError::new_err(e.to_string()))?;
    serde_json::to_string(&answer).map_err(|e| PyValueError::new_err(e.to_string()))
}
#[pyfunction]
fn replay(data: &[u8]) -> PyResult<()> {
    Record::replay(data)
        .map(|_| ())
        .map_err(|e| PyValueError::new_err(e.to_string()))
}
#[pymodule]
fn _tyca(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_function(wrap_pyfunction!(decide_bytes, m)?)?;
    m.add_function(wrap_pyfunction!(execute, m)?)?;
    m.add_function(wrap_pyfunction!(replay, m)?)
}

#[pyfunction]
fn decide_bytes(data: &[u8]) -> u8 {
    tyca::decide_bytes(data)
}
