"""Check the evidence index against declared operations, proofs and tests.

This guards against stale references. The proof and test suites check the
statements themselves. No result is promoted by this script.
"""

import csv
import re
from pathlib import Path
from typing import Literal

from pydantic import BaseModel, ConfigDict

ROOT = Path(__file__).resolve().parents[1]


class Entry(BaseModel):
    model_config = ConfigDict(extra="forbid", str_min_length=1, frozen=True)
    operation: str
    reference: str
    status: Literal["empirical", "conditional", "proved"]
    scope: str
    assumptions: str
    rust: str
    extracted: str
    lean: str
    test: str
    open: str


def check():
    rust = ROOT / "rust"
    request = (
        (rust / "tyca/src/lib.rs")
        .read_text()
        .split("pub enum Request {")[1]
        .split("\n}")[0]
    )
    operations = {
        re.sub(r"(?<!^)([A-Z])", r"_\1", variant).lower()
        for variant in re.findall(r"^    (\w+) \{", request, re.MULTILINE)
    }
    core = set(
        re.findall(
            r"^pub fn (\w+)\(", (rust / "core/src/lib.rs").read_text(), re.MULTILINE
        )
    )
    generated = (ROOT / "lean/TycaRust/Code/Funs.lean").read_text()
    methods = {
        f"{owner}::{method}"
        for path in (rust / "tyca/src").rglob("*.rs")
        for owner, body in re.findall(
            r"^impl (\w+) \{(.*?)^\}", path.read_text(), re.MULTILINE | re.DOTALL
        )
        for method in re.findall(r"^    pub fn (\w+)\(", body, re.MULTILINE)
    }
    tests = {
        name
        for path in rust.glob("*/tests/*.rs")
        for name in re.findall(r"#\[test\]\s+fn (\w+)\(", path.read_text())
    }
    with (ROOT / "spec/claims.tsv").open(newline="") as stream:
        entries = [
            Entry.model_validate(row) for row in csv.DictReader(stream, delimiter="\t")
        ]
    public = [e.operation for e in entries if e.status == "empirical"]
    if set(public) != operations or len(public) != len(operations):
        raise ValueError("Expected one empirical entry per operation")
    if {e.rust for e in entries if e.status != "empirical"} != core:
        raise ValueError("Expected evidence for every public core function")
    for e in entries:
        if e.operation not in operations or e.test not in tests:
            raise ValueError(f"Unknown operation or test for {e.scope}")
        if e.status == "empirical":
            if e.rust not in methods:
                raise ValueError(f"Unknown Rust entry point {e.rust}")
            if e.lean != "-" or e.extracted != "-":
                raise ValueError(f"Unjustified proof reference for {e.operation}")
            continue
        if e.extracted != f"TycaRust.{e.rust}" or not re.search(
            rf"^def {e.rust}\b", generated, re.MULTILINE
        ):
            raise ValueError(f"Missing generated function for {e.rust}")
        module, theorem = e.lean.split(".")
        proof = (ROOT / "lean/Refinement" / f"{module}.lean").read_text()
        if (
            not re.search(rf"^theorem {theorem}\b", proof, re.MULTILINE)
            or f"#print axioms {theorem}" not in proof
        ):
            raise ValueError(f"Missing theorem or axiom check for {e.lean}")
    print(
        f"Evidence index covers {len(public)} operations and {len(core)} public core functions."
    )


if __name__ == "__main__":
    check()
