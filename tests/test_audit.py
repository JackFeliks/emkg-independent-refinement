"""Exercise the transcript auditor without invoking Lean or editing the logs.

Run python3 -B tests/test_audit.py BUILD_LOG CONTROLS_LOG after a full build.
These tests measure sensitivity to transcription errors and altered records.
They cannot authenticate a log or replace a kernel replay.
"""
import argparse
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit


class Transcript:
    """The read-only interface used by both audit entry points."""

    def __init__(self, text):
        self.text = text

    def read_text(self):
        return self.text


def change(text, before, after):
    """Change one occurrence, including when a theorem is reported twice."""
    if not before or before == after or before not in text:
        raise AssertionError(f"Missing or ineffective mutation anchor {before!r}")
    return text.replace(before, after, 1)


def wrong_hash(line):
    """Keep the original length and hex alphabet to exercise value checks."""
    digest = re.search(r"\b(?:[a-f0-9]{64}|[a-f0-9]{40})\b", line)
    if not digest:
        raise AssertionError(f"No digest in {line!r}")
    first = "1" if digest[0][0] == "0" else "0"
    return change(line, digest[0], first + digest[0][1:])


def build_cases(text):
    lines = text.splitlines()
    repeats = next(line for line in lines if line.startswith("Duplicate theorem entries "))
    source = next(line for line in lines if line.startswith("PASS GowdyGlobalODE "))
    dependent = next(line for line in lines if line.startswith("PASS GowdyMode "))
    report = next(line for line in lines if line.startswith("AXIOMS "))
    excluded = [line for line in lines if line.startswith("Excluded runtime declaration ")]

    # GowdyMode imports GowdyGlobalODE. Swapping the two intact records
    # preserves every digest and count while violating the dependency order.
    reversed_order = lines.copy()
    i, j = lines.index(source), lines.index(dependent)
    reversed_order[i], reversed_order[j] = reversed_order[j], reversed_order[i]
    yield "dependency order", "\n".join(reversed_order) + "\n"

    for label, prefix in (
        ("prior snapshot", "Prior SHA256 "),
        ("compiler revision", "Lean (version "),
        ("dependency pin", "Dependency mathlib "),
        ("source digest", "PASS GowdyGlobalODE "),
        ("kernel digest", "Kernel SHA256 "),
    ):
        line = next(line for line in lines if line.startswith(prefix))
        yield label, change(text, line, wrong_hash(line))

    for label, before, after in (
        ("trust flag", "--trust=0", "--trust=1"),
        ("warnings flag", "-DwarningAsError=true", "-DwarningAsError=false"),
        ("missing module", source + "\n", ""),
        ("duplicate module", source, source + "\n" + source),
        ("incorrect module split", "56 new and 1186 prior", "55 new and 1187 prior"),
        ("object reuse", "0 prior objects", "1 prior objects"),
        ("extra axiom report", report, report + "\n" + report),
        ("missing axiom report", report + "\n", ""),
        ("wrong theorem", report, report.replace(" [", "_changed [")),
        ("unexpected axiom", report, report.replace("propext", "otherAxiom")),
        ("missing standard axiom", report, report.replace(", propext", "")),
        ("repeated standard axiom", report, report.replace("propext", "propext, propext")),
        ("missing runtime exclusion", excluded[0] + "\n", ""),
        ("duplicate runtime exclusion", excluded[0], excluded[1]),
        ("unknown runtime name", excluded[0], excluded[0].replace("._unsafe_rec", ".other._unsafe_rec")),
        ("incorrect exclusion count", "unsafe or partial entries 9", "unsafe or partial entries 8"),
        ("unseen duplicate theorem count", repeats, "Duplicate theorem entries with matching types 156"),
        ("replay module count", "Research modules 1242,", "Research modules 1241,"),
        ("replay constant count", "distinct constants 16384", "distinct constants 16385"),
        ("logical constant count", "after replay 16375", "after replay 16374"),
        ("missing replay terminator", "PASS joint kernel replay over Mathlib", ""),
    ):
        yield label, change(text, before, after)

    # The arithmetic still balances. Both totals must match this revision.
    altered = change(text, "distinct constants 16384", "distinct constants 16385")
    yield "consistent but wrong totals", change(altered, "after replay 16375", "after replay 16376")
    yield "extra replay record", text.rstrip("\n") + "\nLoaded 1400 modules\n"


def control_cases(text):
    clean, altered, diagnostic = text.splitlines()[:3]
    for label, before, after in (
        ("clean digest", clean, wrong_hash(clean)),
        ("mutated digest", altered, wrong_hash(altered)),
        ("changed outcome", "REJECT ", "ACCEPT "),
        ("incorrect proof site", diagnostic, diagnostic.replace(":33:36:", ":34:36:")),
        ("added suffix", diagnostic, diagnostic + " unexpected text"),
        ("timeout", "error: unsolved goals", "error: timeout"),
        ("parser failure", "error: unsolved goals", "error: unexpected token"),
        ("missing diagnostic", diagnostic + "\n", ""),
        ("missing control", clean + "\n", ""),
        ("duplicate control", altered, altered + "\n" + altered),
        ("missing control terminator", "PASS six clean controls and six rejected mutations", ""),
    ):
        yield label, change(text, before, after)
    yield "extra control record", text.rstrip("\n") + "\n" + clean + "\n"


def exercise(label, path, verify, cases):
    pristine = path.read_text()
    verify(Transcript(pristine))
    print("PASS accepted original", label)
    rejected = 0
    for name, modified in cases(pristine):
        try:
            with redirect_stdout(StringIO()):
                verify(Transcript(modified))
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f"{label} audit accepted mutation {name!r}")
    print("PASS rejected", rejected, "altered", label, "transcripts")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("controls", type=Path)
    args = parser.parse_args()
    exercise("build", args.build, audit.inspect, build_cases)
    exercise("control", args.controls, audit.controls, control_cases)
