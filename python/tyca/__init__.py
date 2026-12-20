"""TYCA and DTYCA on the same JSON requests as the Rust CLI."""

from importlib.metadata import version
from typing import Any

from pydantic import BaseModel, ConfigDict, JsonValue, TypeAdapter

from . import _tyca
from .domains import (
    DomainType,
    InferenceRegime,
    TypeCheckResult,
    compare_domain_sizes,
    from_tyca_domain,
    type_check,
)


class Report(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid")
    op: str
    result: dict[str, JsonValue] | list[JsonValue]


class Record(BaseModel):
    model_config = ConfigDict(strict=True, extra="forbid")
    request: dict[str, JsonValue]
    report: Report


_json = TypeAdapter(dict[str, JsonValue])


def run(request: dict[str, Any] | bytes | str) -> Record:
    """Analyse a JSON request. Invalid data and exhausted budgets raise ValueError."""
    if isinstance(request, dict):
        data = _json.dump_json(_json.validate_python(request, strict=True))
    else:
        data = request.encode() if isinstance(request, str) else request
    return Record.model_validate_json(_tyca.execute(data))


def replay(record: Record | bytes | str) -> None:
    """Raise ValueError if the stored report differs from the recomputed result."""
    if isinstance(record, Record):
        record = record.model_dump_json()
    _tyca.replay(record.encode() if isinstance(record, str) else record)


def backend() -> str:
    return "pyo3"


def decide_bytes(data: bytes) -> int:
    """Return the compact evidence verdict, with 255 for invalid input."""
    return _tyca.decide_bytes(data)


__version__ = version("tyca")
__all__ = [
    "DomainType",
    "InferenceRegime",
    "Record",
    "Report",
    "TypeCheckResult",
    "__version__",
    "backend",
    "compare_domain_sizes",
    "decide_bytes",
    "from_tyca_domain",
    "replay",
    "run",
    "type_check",
]
