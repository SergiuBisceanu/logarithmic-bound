import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open Set MeasureTheory
namespace PermutationStrips.AngularBlock

/-- Move a height inward by at most `δ`. A full interval contributes its length
`δ` to the moment integral. If the interval reaches the midpoint `b` first,
use the moment bound at `b`. Reflection gives the same estimate on the other half. -/
theorem inward_moment_bound {H w Z : ℝ → ℝ} {b δ M L B : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hM : 0 < M) (hL : 0 ≤ L) (hB : 0 < B)
    (hw : MonotoneOn w (Icc 0 b)) (hw₀ : ∀ t ∈ Icc 0 b, 0 ≤ w t)
    (hH : ∀ t ∈ Icc 0 b, 0 ≤ H t)
    (hdrop : ∀ t ∈ Icc 0 b, ∀ s ∈ Icc t b, H t - H s ≤ L*(s-t))
    (hZ : ∀ t ∈ Icc 0 b, Real.exp (M*(w t*H t)) ≤ Z t)
    (hint : IntegrableOn Z (Icc 0 b)) (havg : (∫ s in Icc 0 b, Z s) ≤ B)
    (hmid : Z b ≤ B) {t : ℝ} (ht : t ∈ Icc 0 b) :
    w t*H t ≤ Real.log (B/δ)/M + w t*L*δ := by
  let q := w t * (H t - L*δ)
  have near (s : ℝ) (hs : s ∈ Icc t b) (hd : s ≤ t+δ) : Real.exp (M*q) ≤ Z s := by
    have hs' : s ∈ Icc 0 b := ⟨ht.1.trans hs.1, hs.2⟩
    have drop : H t-L*δ ≤ H s := by
      linarith [hdrop t ht s hs, mul_le_mul_of_nonneg_left (show s-t ≤ δ by linarith) hL]
    have bound : q ≤ w s*H s :=
      (mul_le_mul_of_nonneg_left drop (hw₀ t ht)).trans
        (mul_le_mul_of_nonneg_right (hw ht hs' hs.1) (hH s hs'))
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound hM.le)).trans (hZ s hs')
  have cost : Real.exp (M*q) ≤ B/δ := by
    apply (le_div_iff₀ hδ).2
    by_cases h : t+δ ≤ b
    · have sub : Icc t (t+δ) ⊆ Icc 0 b := fun _ hs => ⟨ht.1.trans hs.1, hs.2.trans h⟩
      have lo : (∫ _s in Icc t (t+δ), Real.exp (M*q)) ≤ ∫ s in Icc t (t+δ), Z s :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) (hint.mono_set sub)
          measurableSet_Icc (fun s hs => near s ⟨hs.1,hs.2.trans h⟩ hs.2)
      have pos : 0 ≤ᵐ[volume.restrict (Icc 0 b)] Z := by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
        exact (Real.exp_pos _).le.trans (hZ s hs)
      have hi := setIntegral_mono_set hint pos (Filter.Eventually.of_forall sub)
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul] at lo
      calc
        _ = (t+δ-t)*Real.exp (M*q) := by ring
        _ ≤ _ := lo.trans (hi.trans havg)
    · have hb := (near b ⟨ht.2,le_rfl⟩ (le_of_not_ge h)).trans hmid
      exact (mul_le_of_le_one_right (Real.exp_pos _).le hδ₁).trans hb
  have hlog := (Real.le_log_iff_exp_le (div_pos hB hδ)).2 cost
  have hq : q ≤ Real.log (B/δ)/M := (le_div_iff₀ hM).2 (by simpa [mul_comm] using hlog)
  dsimp [q] at hq
  linarith only [hq]

end PermutationStrips.AngularBlock
