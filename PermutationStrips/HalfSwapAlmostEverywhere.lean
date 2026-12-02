import PermutationStrips.HalfSwapEnsemble
import PermutationStrips.AngularAlmostEverywhere

open Set MeasureTheory Filter
open scoped BigOperators
namespace PermutationStrips.HalfSwap
open AngularBlock (radius len logSampleCount)

/-- Logarithmically many depth-k sliding paths suffice eventually at almost every height. -/
theorem profile_eventually_ae {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3) :
    ∃ p : (k : ℕ) → Fin (logSampleCount k) → Path,
      (∀ k i, (p k i).depth = k ∧ (Fintype.card (p k i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ᵐ x : ℝ, x ∈ Ioo (0:ℝ) 1 → ∀ᶠ k in atTop,
        w (radius x) * ((∑ i, len (p k i).pattern x)/(logSampleCount k : ℝ)) ≤ 195/k :=
  AngularBlock.profile_eventually_ae_for slidingFamily (by norm_num [slidingFamily]) sliding_hasStep
    hm hw hmono hi hI

end PermutationStrips.HalfSwap
