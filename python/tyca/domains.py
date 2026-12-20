"""Adapter for the archived domain-only API. All field judgements use Rust."""

from enum import Enum
from typing import Literal

from pydantic import ConfigDict, StrictStr, field_validator
from pydantic.dataclasses import dataclass


class InferenceRegime(str, Enum):
    Definitional = "definitional"
    Protocol = "protocol"
    Theoretical = "theoretical"

    def __str__(self):
        return self.value

    @classmethod
    def _missing_(cls, value):
        if isinstance(value, str):
            return next((r for r in cls if r.value == value.lower()), None)
        return None


def _ids(cases) -> frozenset[str]:
    if not isinstance(cases, (set, frozenset, list, tuple)):
        raise TypeError("Expected a collection of case IDs")
    ids = frozenset(cases)
    if any(not isinstance(c, str) or not c.strip() for c in ids) or len(ids) != len(
        cases
    ):
        raise ValueError("Provide unique nonempty string IDs without coercion")
    return ids


@dataclass(frozen=True, config=ConfigDict(extra="forbid"))
class DomainType:
    predicate: StrictStr
    regime: InferenceRegime
    cases: frozenset[str]

    @field_validator("cases", mode="before")
    @classmethod
    def _nonempty(cls, cases):
        ids = _ids(cases)
        if not ids:
            raise ValueError("DomainType requires at least one case")
        return ids

    def __post_init__(self):
        if not self.predicate.strip():
            raise ValueError("Missing domain predicate")

    @property
    def n_cases(self) -> int:
        return len(self.cases)

    def __len__(self) -> int:
        return self.n_cases

    def intersect(self, other: "DomainType") -> set[str]:
        return set(self.cases & other.cases)

    def is_subset_of(self, other: "DomainType") -> bool:
        return self.cases <= other.cases


def from_tyca_domain(tyca_domain) -> DomainType:
    regime = getattr(tyca_domain.regime, "value", tyca_domain.regime)
    if type(regime) is int:
        if regime not in (0, 1, 2):
            raise ValueError("Unknown historical declaration regime")
        regime = list(InferenceRegime)[regime]
    return DomainType(tyca_domain.predicate, regime, tyca_domain.cases)


def compare_domain_sizes(cases_a, cases_b) -> str:
    a, b = _ids(cases_a), _ids(cases_b)
    if a == b:
        return "identical"
    if a > b:
        return "a_more_general"
    if a < b:
        return "b_more_general"
    return "overlapping" if a & b else "disjoint"


@dataclass(frozen=True, config=ConfigDict(extra="forbid"))
class TypeCheckResult:
    status: Literal["WELL_TYPED", "ILL_TYPED", "TYPE_AMBIGUOUS"]
    expression: str
    intersection_size: int
    regime: str
    warnings: list[str]

    @property
    def is_well_typed(self) -> bool:
        return self.status == "WELL_TYPED"

    @property
    def is_ill_typed(self) -> bool:
        return self.status == "ILL_TYPED"

    @property
    def has_ambiguity_flag(self) -> bool:
        return self.status == "TYPE_AMBIGUOUS"


def type_check(conditions: list[tuple[str, DomainType]]) -> TypeCheckResult:
    """Check only applicability. Negation preserves the declaration's field."""
    from . import run

    if not 1 <= len(conditions) <= 63:
        raise ValueError("Expected 1 to 63 conditions")
    names = [name.removeprefix("~") for name, _ in conditions]
    if any(not n.strip() or n.startswith("~") for n in names):
        raise ValueError("Expected a name with at most one leading ~")
    # Outcome is universally applicable and carries no evidence. Its neutral
    # regime and domain leave the condition intersection unchanged.
    outcome = "outcome"
    while outcome in names:
        outcome += "_"
    population = set().union(*(d.cases for _, d in conditions))
    study = {
        "version": "domain-only",
        "conditions": [
            {"name": name, "regime": d.regime.value, "source": d.predicate}
            for name, (_, d) in zip(names, conditions)
        ],
        "outcome": {"name": outcome, "regime": "definitional", "source": "population"},
        "cases": [
            {
                "id": c,
                "values": ["?" if c in d.cases else "!" for _, d in conditions],
                "outcome": "?",
            }
            for c in sorted(population)
        ],
    }
    problem = {
        "study": study,
        "field": names,
        "scope": "eligible",
        "policy": {"numerator": 1, "denominator": 1, "min_support": 1},
    }
    field = run({"op": "inspect", "problem": problem}).report.result
    status, warnings = {
        "empty": ("ILL_TYPED", ["The intersection of the declared domains is empty."]),
        "theoretical": (
            "TYPE_AMBIGUOUS",
            ["Conditional on a theoretical declaration."],
        ),
        "usable": ("WELL_TYPED", []),
    }[field["typing"]]
    return TypeCheckResult(
        status,
        "·".join(n for n, _ in conditions),
        len(field["eligible"]),
        field["regime"],
        warnings,
    )
