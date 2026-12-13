import Lean.Replay
import Lean

/- Replay the research declarations together against the external Mathlib
environment. Input is a newline-separated list of non-module Lean files.
No user declarations are added to the environment before replay. -/
open Lean

def main (args : List String) : IO Unit := do
  let [filename] := args | throw (IO.userError "Expected module list")
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.readFile filename).splitOn "\n" |>.filter (! ·.isEmpty)
  let env ← importModules #[{module := `Mathlib}] {} (trustLevel := 0)
  let mut found : Std.HashMap Name ConstantInfo := {}
  let mut skipped := 0
  let mut repeated := 0
  let mut seen := 0
  for m in mods do
    let path ← findOLean m.toName
    let parts ← readModuleDataParts #[path]
    let some (data, _) := parts[0]? | throw (IO.userError s!"Missing data for {m}")
    for name in data.constNames, ci in data.constants do
      if name != ci.name then throw (IO.userError s!"Name mismatch {name}")
      if ci.isUnsafe || ci.isPartial then
        skipped := skipped + 1
        IO.println s!"Excluded runtime declaration {name}"
      if let .axiomInfo _ := ci then throw (IO.userError s!"Research axiom {name}")
      if let some prev := found[name]? then
        unless prev.type == ci.type && prev.levelParams == ci.levelParams &&
            prev.isTheorem && ci.isTheorem do
          throw (IO.userError s!"Conflicting duplicate {name}")
        repeated := repeated + 1
      found := found.insert name ci
    seen := seen + 1
    if seen % 200 == 0 then IO.println s!"Loaded {seen} modules"
  IO.println s!"Research modules {seen}, distinct constants {found.size}, unsafe or partial entries {skipped}"
  if found.isEmpty then throw (IO.userError "Empty input")
  IO.println s!"Duplicate theorem entries with matching types {repeated}"
  let checked ← env.replay found
  let mut count := 0
  for (name, ci) in found do
    if ci.isUnsafe || ci.isPartial then continue
    if (checked.toKernelEnv.find? name).isNone then
      throw (IO.userError s!"Missing after replay {name}")
    count := count + 1
  IO.println s!"Kernel constants present after replay {count}"
  for name in [`EMKG.Full.Selector.translate_update,
      `EMKG.Full.Selector.broken_symmetry_tie,
      `EMKG.Full.Selector.orbit_edges,
      `EMKG.Full.Selector.axis_field,
      `EMKG.Full.Selector.radial_path,
      `EMKG.Full.Selector.symmetric_run,
      `EMKG.Full.Selector.hamiltonian_step,
      `EMKG.Full.Selector.uniform_speed,
      `EMKG.Full.Selector.linear_speed,
      `EMKG.Full.Selector.linear_readout,
      `EMKG.Full.Selector.cfl_unique,
      `EMKG.Full.Selector.cfl_picard,
      `EMKG.Full.Selector.Spike.necessary_size,
      `EMKG.Full.Selector.Spike.seed_fails,
      `EMKG.Full.PositiveStep.edge_choice_solution_rate,
      `EMKG.Full.PositiveStep.edge_choice_common,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.axis_path,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.ExactRun.prefix,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.ExactRun.transfer,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.axis_limit,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.axes_from_constraints,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.magnetic_axis,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.family_axis,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.magnetic_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.magnetic_family_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.center_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.BranchLimit.homogeneous_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.BranchLimit.homogeneous_prefix,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.inverse_edges,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.scaled_step,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.growth_of_rate,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.growth_limit,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.cfl_from_constraints,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.general_growth,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.rough_unique,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.sharp_magnetic,
      `Repair.PoissonBound.hessian_identity,
      `Repair.PoissonBound.correction_edge_mass,
      `EMKG.Full.Length.UC.quotient,
      `EMKG.Full.Length.uc_residual_config,
      `EMKG.Full.Length.stage_edge_length,
      `EMKG.Full.PositiveStep.split_edge_residual,
      `EMKG.Full.PositiveStep.reg_ref_actual,
      `EMKG.Full.PositiveStep.reg_ref_solution_rate,
      `EMKG.Full.Selector.cap_compact,
      `EMKG.Full.Selector.cap_convex,
      `EMKG.Full.Selector.cap_interior,
      `EMKG.Full.Selector.regular_run,
      `EMKG.Full.Selector.mixed_band_edges,
      `EMKG.Full.Selector.companion,
      `EMKG.Full.Selector.Rect.moving,
      `EMKG.Full.Selector.gradient_rectangle,
      `EMKG.Full.Selector.velocity_rectangle,
      `EMKG.Full.Selector.partner_force,
      `EMKG.Full.Selector.partner_step,
      `EMKG.Full.Selector.triple_track,
      `EMKG.Full.Selector.cubic_evolution,
      `EMKG.Full.Selector.slope_control,
      `EMKG.Full.Selector.sample_slope,
      `EMKG.Full.Selector.physical_slope,
      `EMKG.Full.Selector.continuumSlope_spatialD,
      `EMKG.Full.Selector.centered_physical_slope,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.edges,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.seed_transfer,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.edges_of_cubic,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_path_full,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_path,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularRun.prefix,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularRun.transfer,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularJoint.uniform,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.RegularJoint.unique,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.regular_limit,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.regular,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.general_regular_all,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.general_regular,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.slopes,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.SlopeLimit.centered,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.Corrected.independent,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.independent_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.electric_extrema,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.rotating_exact,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.transverse_exact,
      `EMKG.Full.Geometry.Charged.initialGrid_edges,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.seed_slopes,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.projected_independent,
      `EMKG.Full.Geometry.Charged.Jets.Cauchy.both_initializations] do
    if (checked.toKernelEnv.find? name).isNone || (env.toKernelEnv.find? name).isSome then
      throw (IO.userError s!"Expected new theorem {name}")
  IO.println "PASS joint kernel replay over Mathlib"
