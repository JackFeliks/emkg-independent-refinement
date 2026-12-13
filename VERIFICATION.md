# Verification record

13 December 2026 · Internal reproduction · Apple silicon · Lean 4.31.0

## What was checked

The [reproduction procedure](REPRODUCE.md) compiles the full closure of [RegularAudit](lean/RegularAudit.lean) with `--trust=0 -DwarningAsError=true`. The aggregate includes earlier audit imports and examples. Importing [RegUnit](lean/RegUnit.lean) alone reaches 1,180 modules. The replay driver and the additional reader checks live outside the research count.

| Check | Result |
|---|---|
| Input comparison | 1,242 indexed Lean files byte-identical to the active source archive |
| Full compilation | 1,186 base modules and 56 regularity modules, zero reused research objects |
| Selected axiom reports in the regularity group | 150 for 100 distinct names, including 50 repeated by the aggregate |
| Replay inventory | 16,384 distinct entries, nine runtime exclusions, 16,375 logical constants present after replay |
| Repeated entries | 154 matching repeats in each clean rebuild and 155 in the earlier staged run |
| Mathematical controls | Six unchanged modules compiled, six isolated edits failed at the expected proof sites |
| Reader checks | Six additional axiom reports after compiling [Prefix](checks/Prefix.lean) |
| Transcript regression | Two unchanged logs accepted, 29 altered build logs and 12 altered control logs rejected |

Two local builds compiled every research file in an empty work directory. The first used four parallel jobs and two Lean threads per job. The second used three jobs and one Lean thread per job, with a separate copy of the prebuilt packages. All 1,242 compiled research objects matched byte for byte between these two builds. Their joint replay and six-control transcripts matched exactly. Module completion order may vary.

The selected reports contained only `propext`, `Classical.choice` and `Quot.sound`. A prior staged build had reused 1,186 research objects after matching sources. A repeat replay of those objects and a fresh run of the 150 axiom queries provided a comparison for the source rebuild.

## What the counts mean

[Kernel.lean](checks/Kernel.lean) starts over an imported Mathlib environment, reads the listed research modules, rejects research axiom declarations and passes the name-indexed collection to Lean's replay mechanism. It checks that selected names appear after replay and were absent from the initial environment. The nine excluded unsafe or partial runtime entries end in `._unsafe_rec`. [audit.py](audit.py) checks their exact names and the totals.

Duplicate theorem entries must have identical types and universe parameters. The map retains one representative per name for joint replay. It does not compare the duplicate proof bodies for equality. The logical count includes definitions and generated helpers. It is not a count of theorems or independently discovered results. An axiom report concerns the named declaration's dependencies. This run uses the same Lean kernel and existing external library builds throughout.

## Why the number of repeated entries can vary

A comparison of the staged build with the first clean rebuild found seven compiled files with different bytes. The sets of 16,384 names matched. A direct Lean comparison of the retained entries found no differences in types, universe parameters or available value expressions, using `Expr.equal` for expressions. The only change in where a name occurred was the generated equation theorem `EMKG.Full.Geometry.Charged.Jets.rate.eq_1`. Both runs recorded it in [TimeJetRateBase](lean/TimeJetRateBase.lean#L8). The earlier run also recorded it in [TimeJetGaussRate](lean/TimeJetGaussRate.lean#L1). The source inputs matched. The cause of the compiler output variation was not established.

Proof bodies of different entries with the same name can differ even within one build. The generated theorem `EMKG.Full.Geometry.Charged.Jets.D.eq_def` illustrates this. As a supplementary check, the kernel accepted all 154 overwritten theorem values from the clean run separately under fresh names in the replayed environment. This checks each given proof against its recorded type with the retained declarations available. It does not show that the proof bodies are identical. The transcript auditor accepts the observed counts 154 and 155 and flags any other count for investigation.

## Deliberate proof changes

[negative.py](negative.py) compiles each unchanged source first. A changed file must fail at the expected location with the expected kind of diagnostic. Missing dependencies, parser failures and resource errors do not qualify.

| Source | Single alteration |
|---|---|
| [RegSeedHessian](lean/RegSeedHessian.lean#L31) | Double the Laplacian side of the squared-mass identity |
| [RegGradMove](lean/RegGradMove.lean#L50) | Weaken a mixed increment hypothesis from quadratic to linear |
| [RegRefMixed](lean/RegRefMixed.lean#L18) | Demand a cubic mixed increment in place of a quadratic one |
| [RegScatterCost](lean/RegScatterCost.lean#L72) | Use $7^2$ in place of $7^3$ in the stencil bound |
| [RegSum](lean/RegSum.lean#L15) | Change $1+3P$ to $1+2P$ in the coupled energy estimate |
| [RegSlope](lean/RegSlope.lean#L20) | Require an additional spatial power in the RMS slope estimate |

These tests establish sensitivity of particular proofs. A failed proof of an altered statement leaves open whether a different argument could establish it.

## Limits of this evidence

The [reader checks](checks/Prefix.lean) derive consequences from the included theorems. They test the correspondence between selected claims and formal statements. The [transcript tests](tests/test_audit.py) exercise a separate Python log parser. They cannot authenticate the compiler, packages or logs. Neither exercise independently validates the formulation of the physical equations, establishes priority, certifies floating-point behavior or supplies a root-finding algorithm. Independent review of the definitions and a fresh reproduction on another installation remain valuable.

## Optional check of overwritten proofs

After the [full run](REPRODUCE.md), use the same shell and work directory. This supplement uses the POSIX patch utility to produce a temporary replay driver. It leaves the original driver and transcripts intact. The patch below adds a separate kernel check of each overwritten theorem after joint replay.

```sh
python3 -B - "$run" <<'PYTHON'
import subprocess, sys
from pathlib import Path
import check
run = Path(sys.argv[1]).resolve()
work = run / "build"
driver = run / "RepeatProofs.lean"
patch = Path("VERIFICATION.md").read_text().split(chr(96)*3 + "diff\n", 1)[1].split(chr(96)*3, 1)[0]
subprocess.run(["patch", "-o", str(driver), "checks/Kernel.lean"],
               input=patch, text=True, check=True)
cmd, env = check.config(work, check.sources()[1], log=False)
print(check.run(cmd + ["--run", str(driver), "modules"], env, work))
PYTHON
```

```diff
--- Kernel.lean
+++ RepeatProofs.lean
@@ -13,6 +13,7 @@
   let env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
   let mut found : Std.HashMap Name ConstantInfo := {}
   let mut skipped := 0
+  let mut discarded : Array TheoremVal := #[]
   let mut repeated := 0
   let mut seen := 0
   for m in mods do
@@ -29,6 +30,8 @@
         unless prev.type == ci.type && prev.levelParams == ci.levelParams &&
             prev.isTheorem && ci.isTheorem do
           throw (IO.userError s!"Conflicting duplicate {name}")
+        let .thmInfo old := prev | throw (IO.userError "Expected repeated theorem")
+        discarded := discarded.push old
         repeated := repeated + 1
       found := found.insert name ci
     seen := seen + 1
@@ -132,4 +135,16 @@
       `EMKG.Full.Geometry.Charged.Jets.Cauchy.both_initializations] do
     if (checked.toKernelEnv.find? name).isNone || (env.toKernelEnv.find? name).isSome then
       throw (IO.userError s!"Expected new theorem {name}")
+  let kernel := checked.toKernelEnv
+  for i in [:discarded.size] do
+    let proof := discarded[i]!
+    let name := Name.num `FreshDuplicateProof i
+    if (kernel.find? name).isSome then throw (IO.userError "Name collision")
+    if proof.value.getUsedConstants.contains proof.name then throw (IO.userError "Direct self-reference")
+    let fresh := { proof with name := name, all := [name] }
+    match kernel.addDeclCore 0 (.thmDecl fresh) (cancelTk? := none) with
+    | .ok extended =>
+      if (extended.find? name).isNone then throw (IO.userError s!"Missing {name}")
+    | .error _ => throw (IO.userError s!"Failed discarded proof {proof.name}")
+  IO.println s!"PASS {discarded.size} overwritten theorem values separately kernel-checked under fresh names"
   IO.println "PASS joint kernel replay over Mathlib"
```
