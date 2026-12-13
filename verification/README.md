# Verifying the evidence

Jacek Feliks · 13 December 2026

[Browse the claims](claims.md) or open the [tab-separated index](claim-index.tsv).
Paper A contributes 91 references and Paper B contributes 69. Each row points to
a file relative to the repository root. Line numbers start at one. A blank
line field indicates a whole file. SHA-256 covers the entire file in either case.

## Start with a question

| Question | Where to look |
|---|---|
| Which initializations and mesh cutoffs does the theorem quantify over? | [Theorem entry](../lean/RegUnit.lean#L48) and [conclusions](../lean/RegEnd.lean#L48) |
| What if the ratio of time step to grid spacing grows without bound? | [Reader check for the large-ratio sequence](../checks/Prefix.lean#L86) |
| What does the interval calculation exclude in the reduced sector? | [Isolation records](../computational/solver/results/uniqueness.json) and [conditional lemma](../computational/lean-additions/Isolation.lean) |
| How far does the eight-step certificate at 8,192 sites reach? | [Enclosure record](../computational/solver/results/validated8192.json) and [audit code](../computational/solver/verify_large.py). Exclusion throughout the sector remains open. |

## Check the records offline

From the repository root, use Python 3.9 or later with the standard library.

```sh
python3 -B verification/verify.py
```

This checks all 160 locators, the linked evidence table, the original proof
files and the archived verification records. The test suite also challenges
each transcript pair with 29 altered build logs and 12 altered control logs.
Use `--quick` to skip only these altered-log tests.

To examine the [first](A-records/first/) or [second](A-records/second/)
run separately, set `run` to the corresponding directory.

```sh
run=verification/A-records/first
python3 -B audit.py "$run/build.txt" "$run/controls.txt"
python3 -B tests/test_audit.py "$run/build.txt" "$run/controls.txt"
```

The audit output corresponds to the first four lines of `checked.txt`. The
remaining lines record six reader queries from a live Lean build. The altered-log
test output corresponds to `regressions.txt`.

## What the records establish

The [archived manifest](proof-31ed91ce9078.sha256) came from commit
`31ed91ce907858c36e4a1f4197482e5f7745505f`. Its 1,265 entries include
the original README, now [PROOF.md](../PROOF.md). The checker verifies those
entries and the manifest itself. The [repository manifest](../SHA256SUMS)
covers the combined distribution.

The two recorded builds on one machine used Lean 4.31.0 and prebuilt external
libraries. Each compiled all [1,242 research modules](A-records/ACTIVE_SOURCES.sha256)
from source. Their lists of compiled object hashes agree. Each replay recorded
16,375 logical constants after nine runtime exclusions and 154 repeated theorem
entries. See the [verification record](../VERIFICATION.md) for the earlier
staged run with 155 repeats and the scope of the kernel checks.

These checks establish consistency with recorded files. They cannot authenticate
a run, evaluate a mathematical interpretation or validate the solver's machine
arithmetic. To reproduce the results, follow the [Lean build instructions](../REPRODUCE.md)
and [computational instructions](../computational/README.md). The latter also
cover the extra Lean modules for Paper B and the multiplicity example in Paper A.
