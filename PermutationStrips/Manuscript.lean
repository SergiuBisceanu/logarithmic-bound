import PermutationStrips.HalfSwapEnsemble
import Lean.Util.CollectAxioms

/-!
# The manuscript's depth-sized list of half-swap paths

This is a specialization of the existing arbitrary-sample-size moment theorem,
not a new geometric construction. The paths belong to the existing formal
family, whose individual scales satisfy `16 ≤ u`.

This module is included in the default project build. The pinned toolchain and
verification record are documented in `verification/README.md`.
-/

open Set MeasureTheory
open scoped BigOperators

namespace PermutationStrips.HalfSwap

open AngularBlock (len radius)

noncomputable section

/-- Exactly `k` depth-`k` half-swap paths, each within the manuscript's
`exp (8*k)` square budget, control every interior height with an absolute
constant. This uses the existing moment theorem with sample size `M = k`. -/
theorem exists_depth_many_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0 : ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0 : ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0 : ℝ) (1/2)))
    (hI : (∫ r in Ioc (0 : ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0 < k) :
    ∃ p : Fin k → Path,
      (∀ i, (p i).depth = k ∧
        (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        w (radius t) * ((∑ i, len (p i).pattern t)/(k : ℝ)) ≤ 2817/k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨p, hp, h⟩ := AngularBlock.exists_moment_ensemble_for slidingFamily
    (by norm_num [slidingFamily]) sliding_hasStep hm hw hmono hi hI k k hk hk
  refine ⟨p, hp, fun t ht => ?_⟩
  apply (h t ht).trans
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right hk').mpr
  linarith [Real.log_two_lt_d9]

end
end PermutationStrips.HalfSwap

#print axioms PermutationStrips.HalfSwap.exists_depth_many_ensemble

run_cmd
  let env ← Lean.getEnv
  let (_, result) :=
    ((Lean.CollectAxioms.collect
      ``PermutationStrips.HalfSwap.exists_depth_many_ensemble).run env).run {}
  for ax in result.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom in the manuscript path specialization: {ax}"
