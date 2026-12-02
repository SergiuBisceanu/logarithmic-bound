import PermutationStrips.HalfSwapBudget
import PermutationStrips.Shuffle
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! A red piece moving halfway across the square sweeps past a stationary blue
piece. Averaging over just this one sweep gives a quadratic gain at every
interior height. -/

open Set MeasureTheory
open scoped ENNReal

namespace PermutationStrips.HalfSwap

private noncomputable def radius (t s : ℝ) : ℝ := t / (2 * (1+s))

private theorem radius_range {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    radius t s ∈ Icc (t/4) (t/2) := by
  obtain ⟨hl,hu⟩ := hs
  have hd : 0 < 2*(1+s) := by linarith
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hu)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [mul_nonneg ht.le hl]

private theorem inverse_radius {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    t / (2 * radius t s) - 1 = s := by
  have hd : (1+s) ≠ 0 := by linarith [hs.1]
  unfold radius
  field_simp [hd,ht.ne']
  ring

private theorem radius_image {t : ℝ} (ht : 0 < t) :
    radius t '' Icc (0:ℝ) 1 = Icc (t/4) (t/2) := by
  apply Subset.antisymm
  · rintro _ ⟨s,hs,rfl⟩
    exact radius_range ht hs
  · rintro r ⟨hr₁,hr₂⟩
    have hr : 0 < 2*r := by linarith
    refine ⟨t/(2*r)-1, ⟨?_,?_⟩, ?_⟩
    · have h : 1 ≤ t/(2*r) := (le_div_iff₀ hr).mpr (by linarith)
      linarith
    · have h : t/(2*r) ≤ 2 := (div_le_iff₀ hr).mpr (by linarith)
      linarith
    · unfold radius
      field_simp [ht.ne',show r ≠ 0 by linarith]
      ring

private theorem radius_deriv {t s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    HasDerivAt (radius t) (-(radius t s / (1+s))) s := by
  have hd : 1+s ≠ 0 := by linarith [hs.1]
  have h : HasDerivAt (fun v : ℝ => 2 * (1+v)) (2*(0+1)) s :=
    ((hasDerivAt_const s (1:ℝ)).add (hasDerivAt_id s)).const_mul 2
  convert (hasDerivAt_const s t).div h (mul_ne_zero (by norm_num) hd) using 1
  unfold radius
  field_simp [hd]
  ring

private theorem root_lower {t s : ℝ} (ht : 0 < t) (hs : s ∈ Icc (0:ℝ) 1) :
    Real.sqrt t / 4 ≤ Real.sqrt (radius t s) / (1+s) := by
  have hr := (radius_range ht hs).1
  have hsq := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_div ht.le,show Real.sqrt 4 = 2 by norm_num] at hsq
  apply (le_div_iff₀ (by linarith [hs.1])).mpr
  nlinarith [mul_nonneg (Real.sqrt_nonneg t) (sub_nonneg.mpr hs.2)]

/-- On the window where a red strip sweeps across one blue strip, the integral
of the overlap against the scale law dominates the square of the old length. -/
theorem weighted_overlap_window {F : Set ℝ} (hF : MeasurableSet F)
    (hunit : F ⊆ Icc 0 1) {t : ℝ} (ht : 0 < t) :
    Real.sqrt t * (volume F).toReal ^ 2 / 8 ≤
      ∫ r in Icc (t/4) (t/2),
        (Shuffle.overlap F (t/(2*r)-1)).toReal / Real.sqrt r := by
  let H := fun s : ℝ => (Shuffle.overlap F s).toReal
  let w := fun s : ℝ => Real.sqrt (radius t s) / (1+s)
  have HM : Measurable H := (Shuffle.measurable_overlap hF).ennreal_toReal
  have H0 (s : ℝ) : 0 ≤ H s := ENNReal.toReal_nonneg
  have H1 (s : ℝ) : H s ≤ 1 := by
    have he : Shuffle.overlap F s ≤ volume (Icc (0:ℝ) 1) := measure_mono (fun x hx => hunit hx.1)
    simpa [H] using ENNReal.toReal_mono (by simp) he
  have HI : IntegrableOn H (Icc (0:ℝ) 1) := by
    apply IntegrableOn.of_bound measure_Icc_lt_top HM.aestronglyMeasurable 1
    filter_upwards with s
    simpa [Real.norm_eq_abs,abs_of_nonneg (H0 s)] using H1 s
  have wI : IntegrableOn (fun s => w s * H s) (Icc (0:ℝ) 1) := by
    have M : Measurable w := by dsimp [w,radius]; fun_prop
    apply IntegrableOn.of_bound measure_Icc_lt_top (M.mul HM).aestronglyMeasurable (Real.sqrt t)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with s hs
    have dr := radius_range ht hs
    have hden : 1 ≤ 1+s := by linarith [hs.1]
    have w0 : 0 ≤ w s := div_nonneg (Real.sqrt_nonneg _) (by linarith)
    have w1 : w s ≤ Real.sqrt t := (div_le_self (Real.sqrt_nonneg _) hden).trans
      (Real.sqrt_le_sqrt (by linarith [dr.2]))
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg w0 (H0 s))]
    exact (mul_le_of_le_one_right w0 (H1 s)).trans w1
  have hinj : InjOn (radius t) (Icc (0:ℝ) 1) := by
    intro s hs q hq he
    calc
      s = t/(2*radius t s)-1 := (inverse_radius ht hs).symm
      _ = t/(2*radius t q)-1 := congrArg (fun r : ℝ => t/(2*r)-1) he
      _ = q := inverse_radius ht hq
  have hchange :
      (∫ r in Icc (t/4) (t/2), H (t/(2*r)-1) / Real.sqrt r) =
      ∫ s in Icc (0:ℝ) 1, w s * H s := by
    rw [← radius_image ht, integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
      (fun s hs => (radius_deriv (t:=t) hs).hasDerivWithinAt)
      hinj]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    have dr := radius_range ht hs
    have hr : 0 < radius t s := by linarith [dr.1]
    have hd : 0 < 1+s := by linarith [hs.1]
    change |-(radius t s / (1+s))| • (H (t/(2*radius t s)-1)/Real.sqrt (radius t s)) = w s * H s
    rw [inverse_radius ht hs,abs_neg,abs_of_nonneg (div_nonneg hr.le hd.le),smul_eq_mul]
    dsimp [w]
    field_simp [hd.ne', (Real.sqrt_pos.mpr hr).ne']
    nlinarith only [congrArg (fun z : ℝ => z * H s) (Real.sq_sqrt hr.le)]
  have hsq := Shuffle.overlap_interval hF hunit
  rw [intervalIntegral.integral_of_le (by norm_num), restrict_Ioc_eq_restrict_Icc] at hsq
  change _ ≤ ∫ r in _, H _ / _
  rw [hchange]
  calc
    _ ≤ (Real.sqrt t / 4) * ∫ s in Icc (0:ℝ) 1, H s := by
      change (volume F).toReal ^ 2 ≤ 2 * ∫ s in Icc (0:ℝ) 1, H s at hsq
      nlinarith [mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg t)]
    _ = ∫ s in Icc (0:ℝ) 1, (Real.sqrt t / 4) * H s := (integral_const_mul _ _).symm
    _ ≤ _ := setIntegral_mono_on (HI.const_mul _) wI measurableSet_Icc
      (fun s hs => mul_le_mul_of_nonneg_right (root_lower ht hs) (H0 s))


/-- Saving obtained from all radii in the scale law, including the total width
of the disjoint neighbouring pairs. Only the single exchange window is needed. -/
theorem weighted_overlap {F : Set ℝ} (hF : MeasurableSet F) (hunit : F ⊆ Icc 0 1)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    Real.sqrt t * (volume F).toReal ^ 2 / 64 ≤
      ∫ r in Ioc (0:ℝ) (1/4), (1 / Real.sqrt r) *
        ((Shuffle.overlap F (t/(2*r)-1)).toReal / 8) := by
  let h := fun r : ℝ => (Shuffle.overlap F (t/(2*r)-1)).toReal / Real.sqrt r
  let W := Icc (t/4) (t/2)
  let D := Ioc (0:ℝ) (1/4)
  have nonnegH (r : ℝ) : 0 ≤ h r := div_nonneg ENNReal.toReal_nonneg (Real.sqrt_nonneg _)
  have hm : Measurable h := by
    have hg : Measurable (fun r : ℝ => t/(2*r)-1) := by fun_prop
    exact ((Shuffle.measurable_overlap hF).ennreal_toReal.comp hg).div Real.continuous_sqrt.measurable
  have hint : IntegrableOn h D := by
    apply HalfSwapBudget.density_integrable.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=D) measurableSet_Ioc] with r hr
    have he : Shuffle.overlap F (t/(2*r)-1) ≤ volume (Icc (0:ℝ) 1) :=
      measure_mono (fun x hx => hunit hx.1)
    have hlen : (Shuffle.overlap F (t/(2*r)-1)).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono (by simp) he
    rw [Real.norm_eq_abs,abs_of_nonneg (nonnegH r)]
    exact div_le_div_of_nonneg_right hlen (Real.sqrt_nonneg _)
  have hsub : W ⊆ D := fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have hle : (∫ r in W, h r) ≤ ∫ r in D, h r :=
    setIntegral_mono_set hint (Filter.Eventually.of_forall nonnegH) (Filter.Eventually.of_forall hsub)
  have hlow : Real.sqrt t * (volume F).toReal ^ 2 / 8 ≤ ∫ r in W, h r :=
    weighted_overlap_window hF hunit ht
  calc
    _ ≤ (∫ r in D, h r)/8 := by linarith
    _ = _ := by
      rw [← integral_div]
      apply integral_congr_ae
      filter_upwards with r
      dsimp [h]
      ring

end PermutationStrips.HalfSwap
