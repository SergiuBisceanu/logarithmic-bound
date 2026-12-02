import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two scalar estimates for an area shuffle: finite expected logarithmic
cost and an integrated gain proportional to the square of the old area. -/

namespace PermutationStrips.HalfSwapBudget

open Set MeasureTheory

noncomputable section

def price (r : ℝ) : ℝ := 1 + Real.log (2/r)

private theorem inv_sqrt_eq (x : ℝ) (hx : 0 ≤ x) : (Real.sqrt x)⁻¹ = x ^ (-(1/2):ℝ) := by
  rw [Real.rpow_neg hx,Real.sqrt_eq_rpow]

private theorem inv_sqrt_integrable : IntervalIntegrable (fun x : ℝ => (Real.sqrt x)⁻¹) volume 0 1 := by
  apply (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (by norm_num : (-1:ℝ) < -(1/2))).congr
  intro t ht
  rw [uIoc_of_le zero_le_one] at ht
  exact (inv_sqrt_eq t ht.1.le).symm

private theorem inv_sqrt_integral : (∫ t in (0:ℝ)..1, (Real.sqrt t)⁻¹) = 2 := by
  calc
    _ = ∫ t in (0:ℝ)..1, t^(-(1/2):ℝ) := by
      apply intervalIntegral.integral_congr
      intro t ht; exact inv_sqrt_eq t (by rw [uIcc_of_le zero_le_one] at ht; exact ht.1)
    _ = _ := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num

private theorem power_integrable {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun r : ℝ => r ^ p) (Ioc 0 (1/4:ℝ)) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
  exact intervalIntegral.intervalIntegrable_rpow' hp

theorem density_integrable :
    IntegrableOn (fun r : ℝ => 1 / Real.sqrt r) (Ioc 0 (1/4:ℝ)) := by
  apply (power_integrable (by norm_num : (-1:ℝ) < -(1/2))).congr_fun _ measurableSet_Ioc
  intro r hr
  simpa only [one_div] using (inv_sqrt_eq r hr.1.le).symm

theorem price_integrable :
    IntegrableOn (fun r : ℝ => (1 / Real.sqrt r) * price r) (Ioc 0 (1/4:ℝ)) := by
  let c : ℝ := 4 * (2:ℝ) ^ (1/4:ℝ)
  have maj := (power_integrable (by norm_num : (-1:ℝ) < -(1/2))).add
    ((power_integrable (by norm_num : (-1:ℝ) < -(3/4))).const_mul c)
  apply maj.mono' (by dsimp [price]; fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with r hr
  have hp : 0 < r := hr.1
  have hlog := Real.log_le_rpow_div (x := 2/r) (by positivity) (show (0:ℝ) < 1/4 by norm_num)
  rw [Real.div_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le, div_eq_mul_inv ((2:ℝ)^(1/4:ℝ)),
    ← Real.rpow_neg hp.le] at hlog
  have hprice : price r ≤ 1 + c * r ^ (-(1/4):ℝ) := by
    dsimp [price,c]
    linarith
  have hnn : 0 ≤ price r := by
    dsimp [price]
    have := Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith [hr.2]) : 1 ≤ 2/r)
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) hnn), one_div,
    inv_sqrt_eq r hp.le]
  have prod : r ^ (-(1/2):ℝ) * r ^ (-(1/4):ℝ) = r ^ (-(3/4):ℝ) := by
    rw [← Real.rpow_add hp]; norm_num
  have h := mul_le_mul_of_nonneg_left hprice (Real.rpow_nonneg hp.le (-(1/2):ℝ))
  change r ^ (-(1/2):ℝ) * price r ≤ r ^ (-(1/2):ℝ) + c * r ^ (-(3/4):ℝ)
  rw [← prod]
  linarith [show r ^ (-(1/2):ℝ) * (1+c*r ^ (-(1/4):ℝ)) =
    r ^ (-(1/2):ℝ) + c*(r ^ (-(1/2):ℝ) * r ^ (-(1/4):ℝ)) by ring]

private def envelope (t : ℝ) : ℝ := (Real.sqrt t)⁻¹ + (Real.sqrt (1-t))⁻¹

private theorem envelope_bound : IntegrableOn envelope (Icc (0:ℝ) 1) ∧
    (∫ t in Icc (0:ℝ) 1, envelope t) = 4 := by
  have hr : IntervalIntegrable (fun t : ℝ => (Real.sqrt (1-t))⁻¹) volume 0 1 := by
    convert (inv_sqrt_integrable.comp_sub_left 1).symm using 1 <;> norm_num
  have hi : IntervalIntegrable envelope volume 0 1 := inv_sqrt_integrable.add hr
  constructor
  · rw [IntegrableOn, ← restrict_Ioc_eq_restrict_Icc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    dsimp [envelope]
    rw [intervalIntegral.integral_add inv_sqrt_integrable hr,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => (Real.sqrt t)⁻¹),
      sub_self, sub_zero, inv_sqrt_integral]
    norm_num

/-- Weighted Cauchy--Schwarz on the unit interval. The constant 4 is enough;
the exact mass of the reciprocal weight is 2√2. -/
theorem weighted_height {f : ℝ → ℝ} (hi : IntegrableOn f (Icc (0:ℝ) 1))
    (hf : ∀ t ∈ Icc (0:ℝ) 1, |f t| ≤ 1) :
    (∫ t in Icc (0:ℝ) 1, f t)^2 ≤
      4 * ∫ t in Icc (0:ℝ) 1, Real.sqrt (min t (1-t)) * (f t)^2 := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  let a := (∫ t, f t ∂μ) / 4
  let w := fun t : ℝ => Real.sqrt (min t (1-t))
  have hg : Integrable (fun t => w t * (f t)^2) μ := by
    apply IntegrableOn.of_bound measure_Icc_lt_top
      ((show Continuous w by dsimp [w]; fun_prop).aestronglyMeasurable.mul (hi.1.pow 2)) 1
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    have hw : w t ≤ 1 := by
      dsimp [w]
      apply (Real.sqrt_le_one).2
      exact (min_le_left ..).trans ht.2
    have hsq : (f t)^2 ≤ 1 := by
      obtain ⟨hl,hu⟩ := abs_le.mp (hf t ht)
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (by linarith : 0 ≤ f t + 1)]
    change ‖w t * (f t)^2‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (show 0 ≤ w t from Real.sqrt_nonneg _) (sq_nonneg _))]
    simpa using mul_le_mul hw hsq (sq_nonneg _) zero_le_one
  have ae : ∀ᵐ t ∂μ, t ∈ Ioo (0:ℝ) 1 := by
    dsimp [μ]
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have tangent : ∀ᵐ t ∂μ, 2*a*f t ≤ w t*(f t)^2 + a^2 * envelope t := by
    filter_upwards [ae] with t ht
    have pos : 0 < w t := Real.sqrt_pos.mpr (lt_min ht.1 (sub_pos.mpr ht.2))
    have invle : (w t)⁻¹ ≤ envelope t := by
      dsimp [w,envelope]
      rcases le_total t (1-t) with h|h
      · rw [min_eq_left h]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg (1-t))]
      · rw [min_eq_right h]; linarith [inv_nonneg.mpr (Real.sqrt_nonneg t)]
    have base : 2*a*f t ≤ w t * (f t)^2 + a^2 * (w t)⁻¹ := by
      rw [← div_eq_mul_inv, add_div' _ _ _ pos.ne', le_div_iff₀ pos]
      nlinarith [sq_nonneg (w t * f t - a)]
    linarith [mul_le_mul_of_nonneg_left invle (sq_nonneg a)]
  have sum := integral_mono_ae (hi.const_mul (2*a)) (hg.add (envelope_bound.1.const_mul (a^2))) tangent
  change (∫ t, (2*a)*f t ∂μ) ≤ ∫ t, w t*(f t)^2 + a^2*envelope t ∂μ at sum
  rw [integral_add hg (envelope_bound.1.const_mul (a^2)), integral_const_mul,
    integral_const_mul] at sum
  change 2*a*(∫ t, f t ∂μ) ≤ _ + a^2*(∫ t in Icc (0:ℝ) 1, envelope t) at sum
  rw [envelope_bound.2] at sum
  change (∫ t, f t ∂μ)^2 ≤ 4 * ∫ t, w t * (f t)^2 ∂μ
  dsimp only [a] at sum
  nlinarith

end
end PermutationStrips.HalfSwapBudget
