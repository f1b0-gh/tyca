"""Exercise the installed wheel and the release executable on identical inputs."""

import json
import subprocess
import sys
from pathlib import Path

from pydantic import TypeAdapter
from tyca import Record, decide_bytes, replay, run

root = Path(__file__).resolve().parents[1]
parsed = TypeAdapter(Record)
requests = [f.read_bytes() for f in sorted((root / "examples").glob("*.json"))]
records = []
for data in requests:
    output = subprocess.run([sys.argv[1]], input=data, capture_output=True, check=True)
    records.append(parsed.validate_json(output.stdout))
# Exercise both call orders, fresh objects, string and byte paths.
for i in [*range(len(requests)), *reversed(range(len(requests)))]:
    result = run(requests[i])
    if result != records[i] or result != run(result.request):
        raise ValueError(f"Different records for {result.report.op}")
    replay(result)

bad = records[0].model_dump()
bad["report"]["result"] = {"forged": True}
for action, argument in [(run, b"{}"), (replay, json.dumps(bad))]:
    try:
        action(argument)
    except ValueError:
        continue
    raise ValueError("Invalid input accepted")
print(
    f"Verified the installed wheel on {len(records)} examples, both orders and malformed inputs."
)


def check_domains():
    from tyca import (
        DomainType,
        InferenceRegime,
        backend,
        compare_domain_sizes,
        from_tyca_domain,
        type_check,
    )

    if backend() != "pyo3":
        raise ValueError("Unexpected wheel backend")
    a = DomainType("voted", InferenceRegime.Protocol, {"1", "2"})
    b = DomainType("eligible", "protocol", {"2", "3"})
    c = DomainType("disputed", "Theoretical", {"1", "3"})
    pair = type_check([("A", a), ("~B", b)])
    if (
        not pair.is_well_typed
        or pair.intersection_size != 1
        or pair.expression != "A·~B"
    ):
        raise ValueError("Domain projection mismatch")
    if not type_check([("A", a), ("C", c)]).has_ambiguity_flag:
        raise ValueError("Lost theoretical regime")
    triple = type_check([("A", a), ("B", b), ("C", c)])
    if not triple.is_ill_typed or triple.intersection_size:
        raise ValueError("Pairwise overlap mistaken for triple overlap")
    if (
        from_tyca_domain(a) != a
        or compare_domain_sizes(b.cases, c.cases) != "overlapping"
    ):
        raise ValueError("Domain conversion failed")
    for cases in (set(), {1, "1"}, {" "}):
        try:
            DomainType("voted", "protocol", cases)
        except ValueError:
            continue
        raise ValueError("Ambiguous ID accepted")
    print("Verified the installed domain adapter.")


check_domains()

for packet, code in [
    ([3, 4, 1, 4, 4, 4, 5], 3),
    ([3, 4, 1, 4, 4, 4, 5, 5], 5),
    ([1, 1, 1, 3], 4),
    ([1, 1, 1, 9], 0),
    ([1, 1, 1, 0], 1),
    ([1, 1, 1, 8], 2),
    ([1, 1], 255),
    ([1, 1, 1, 9, 255], 255),
]:
    data = bytes(packet)
    raw = subprocess.run(
        [sys.argv[1], "--binary", "-"], input=data, capture_output=True, check=True
    ).stdout
    if raw != bytes([code]) or decide_bytes(data) != code:
        raise ValueError(f"Different binary decision for {packet}")
print("Verified all decision codes on the binary interfaces.")
