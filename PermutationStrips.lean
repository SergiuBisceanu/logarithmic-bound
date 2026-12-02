import PermutationStrips.Conjecture
import PermutationStrips.TheoremTwo
import PermutationStrips.Schedule
import PermutationStrips.Sampling
import PermutationStrips.AngularFiniteTests
import PermutationStrips.AngularAlmostEverywhere
import PermutationStrips.HalfShiftBoundary
import PermutationStrips.AngularPathDiagonal
import PermutationStrips.HalfSwapAngular
import PermutationStrips.AngularContinuum
import Lean.Util.CollectAxioms

/-!
# Certification of the strip conjecture and the sharp angular profile

`PermutationStrips.Conjecture.kaczynski_second_conjecture` gives the order of
both attained minima using the stationary-blue half-swap for the upper bound.
The angular grid witness gives another proof in
`PermutationStrips.Angular.permutation_upper_from_profile`. The lower leading
constants are in `PermutationStrips.Conjecture.lower_leading_constants`.
`PermutationStrips.Angular.sharp_angular_profile` constructs the Euclidean
length-one compact witness and gives both extremal laws. The half-swap's
successive neighbours are covered by `PermutationStrips.HalfSwap.shell_saving`
and `PermutationStrips.HalfSwap.phase_shell_average`. One choice for all
weighted test heights is `PermutationStrips.HalfSwap.weighted_shell`. The continuum estimate
is `PermutationStrips.AngularBlock.inward_moment_bound`.
`PermutationStrips.Angular.critical_grid_rate` gives the critical log-log loss.
`PermutationStrips.AngularBlock.exists_linear_ensemble` gives 128k paths of
exactly k shuffles and the weighted section bound 199/k at every interior height.
`PermutationStrips.AngularBlock.exists_hard_profile` gives the matching worst-case
linear lower bound for the angular mean under the same square budget.
`PermutationStrips.AngularBlock.fixed_profile_obstruction` assigns to each prescribed
sublinear sample count a fixed profile defeating it along unbounded depths.
`PermutationStrips.AngularBlock.profile_eventually_ae` gives the bound 195/k
eventually at almost every height with a logarithmic number of paths.
`PermutationStrips.AngularBlock.halfShift_slots_ge` proves the k/6 lower bound
for the number of slots per half under the finite block's diameter constraint.

The default build checks the transitive dependencies of every public declaration
in the project namespace against Lean's three standard axioms.
-/

run_cmd
  let env ← Lean.getEnv
  let check : Lean.CollectAxioms.M Unit := do
    for (name, _) in env.constants.toList do
      if `PermutationStrips |>.isPrefixOf name then
        Lean.CollectAxioms.collect name
  let (_, result) := (check.run env).run {}
  for ax in result.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in the strip proofs: {ax}"
