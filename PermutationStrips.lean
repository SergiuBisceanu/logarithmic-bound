import PermutationStrips.Conjecture
import PermutationStrips.TheoremTwo
import PermutationStrips.HalfSwapUpper
import PermutationStrips.Schedule
import PermutationStrips.Sampling
import PermutationStrips.AngularFiniteTests
import PermutationStrips.AngularAlmostEverywhere
import PermutationStrips.HalfShiftBoundary
import PermutationStrips.AngularPathDiagonal
import PermutationStrips.HalfSwapAngular
import PermutationStrips.AngularContinuum
import PermutationStrips.AngularFiniteBlock
import PermutationStrips.HalfSwapAlmostEverywhere
import PermutationStrips.HalfSwapPathLower
import PermutationStrips.HalfSwapBoundary
import PermutationStrips.Manuscript
import Lean.Util.CollectAxioms

/-!
# Permutation strips and sharp Favard decay

`PermutationStrips.Angular.sharp_angular_profile_elementary` constructs the
compact witness of Theorem 2 from sliding strips. Each block contains a list
of k² paths, their half-shift packing, and its reflection. The estimate uses
the mean section length. `PermutationStrips.Angular.sharp_angular_profile_sliding`
gives the same conclusions with a list of linear size.

`PermutationStrips.Angular.permutation_upper_from_profile` deduces the
strip-area upper bound by taking the angular weight zero.
`PermutationStrips.Conjecture.kaczynski_second_conjecture` uses that deduction
for both minima. `PermutationStrips.Conjecture.kaczynski_letter_bounds` states
the inequalities for every n ≥ 2. In Lean, `Conjecture.beta` denotes the
letter’s free-top minimum and `Conjecture.alpha` the permutation minimum.
`PermutationStrips.HalfSwap.permutation_upper` gives the
independent direct area bound. The lower leading constants are in
`PermutationStrips.Conjecture.lower_leading_constants`.

For the path count, `PermutationStrips.HalfSwap.exists_depth_many_ensemble`
gives exactly k paths of depth k, each with at most exp(8k) squares.
`PermutationStrips.HalfSwap.exists_hard_profile` gives the matching lower
order for the formal path family, whose scales satisfy u ≥ 16.
`PermutationStrips.HalfSwap.fixed_profile_obstruction` deals with a fixed
sublinear budget, and `PermutationStrips.HalfSwap.profile_eventually_ae` gives
the almost-everywhere bound for a logarithmic list. The packing obstruction is
`PermutationStrips.HalfSwap.halfShift_slots_ge`. The corresponding results
for the original two-colour shuffles are in `PermutationStrips.AngularBlock`.

Run `lake build` from the repository root to check the certificate.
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
