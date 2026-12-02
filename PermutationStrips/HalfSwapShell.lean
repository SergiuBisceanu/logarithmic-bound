import PermutationStrips.Shuffle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! As a red strip passes successive stationary blue strips, its displacement
in strip widths repeats modulo two. A complete period contains a full sweep
of the positive overlap of the inserted section. -/

open Set MeasureTheory
namespace PermutationStrips.HalfSwap
noncomputable section

def phaseGain (F : Set ℝ) (z : ℝ) : ℝ :=
  (Shuffle.overlap F (2 * Int.fract z - 1)).toReal

theorem measurable_phaseGain {F : Set ℝ} (hF : MeasurableSet F) : Measurable (phaseGain F) :=
  (Shuffle.measurable_overlap hF).ennreal_toReal.comp
    ((measurable_const.mul measurable_fract).sub measurable_const)

theorem phaseGain_le_one {F : Set ℝ} (hu : F ⊆ Icc (0:ℝ) 1) (z : ℝ) : phaseGain F z ≤ 1 := by
  have he : Shuffle.overlap F (2 * Int.fract z - 1) ≤ volume (Icc (0:ℝ) 1) :=
    measure_mono fun x hx => hu hx.1
  simpa [phaseGain] using ENNReal.toReal_mono (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤) he

private theorem phase_integrable {F : Set ℝ} (hF : MeasurableSet F)
    (hu : F ⊆ Icc (0:ℝ) 1) (a b : ℝ) :
    IntervalIntegrable (phaseGain F) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound measure_Ioc_lt_top (measurable_phaseGain hF).aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ phaseGain F z from ENNReal.toReal_nonneg)]
  exact phaseGain_le_one hu z

private theorem phase_period (F : Set ℝ) : Function.Periodic (phaseGain F) 1 :=
  fun x => by simp [phaseGain,Int.fract_add_one]

theorem period_gain {F : Set ℝ} (hF : MeasurableSet F) (hu : F ⊆ Icc (0:ℝ) 1) :
    (volume F).toReal^2 / 4 ≤ ∫ z in (0:ℝ)..1, phaseGain F z := by
  let f := fun s => (Shuffle.overlap F s).toReal
  have eqs : (∫ z in (1/2:ℝ)..1, phaseGain F z) = ∫ z in (1/2:ℝ)..1, f (2*z+(-1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num),
      ← restrict_Ioo_eq_restrict_Ioc]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro z hmem
    have hfract := Int.fract_eq_self.mpr (show 0 ≤ z ∧ z < 1 from
      ⟨by linarith [hmem.1],hmem.2⟩)
    simp [phaseGain,f,hfract,sub_eq_add_neg]
  have sub := intervalIntegral.integral_comp_mul_add (a:=(1/2:ℝ)) (b:=1) f
    (by norm_num : (2:ℝ) ≠ 0) (-1)
  rw [show (2:ℝ)*(1/2)+(-1) = 0 by norm_num,
    show (2:ℝ)*1+(-1) = 1 by norm_num,smul_eq_mul,inv_eq_one_div] at sub
  have mono := intervalIntegral.integral_mono_interval (f:=phaseGain F) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) ≤ 1) (le_rfl : (1:ℝ) ≤ 1)
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (phase_integrable hF hu 0 1)
  have old := Shuffle.overlap_interval hF hu
  change _ ≤ 2 * ∫ s in (0:ℝ)..1, f s at old
  linarith

/-- On every admissible scale interval, the mean of the certified single-pair
gain is at least the square of the old length divided by 128. -/
theorem phase_shell_average {F : Set ℝ} (hF : MeasurableSet F) (hu : F ⊆ Icc (0:ℝ) 1)
    {U τ : ℝ} (ht : 0 < τ) (hL : 8 ≤ τ*U) :
    (volume F).toReal^2 / 128 ≤ (∫ u in U..2*U, phaseGain F (τ*u) / 16) / U := by
  let L := τ*U
  have hL' : 8 ≤ L := hL
  have hp : 0 < U := pos_of_mul_pos_right (by linarith : 0 < τ*U) ht.le
  let n : ℤ := ⌊L⌋
  have hlo : L/2 ≤ (n:ℝ) := by
    have := Int.lt_floor_add_one L
    dsimp [n]; linarith
  have hhi : (n:ℝ) ≤ L := Int.floor_le L
  let q := phaseGain F
  have hn := (phase_period F).intervalIntegral_add_zsmul_eq n L (phase_integrable hF hu)
  have h1 := (phase_period F).intervalIntegral_add_eq L 0
  simp only [zero_add] at h1
  simp only [zsmul_eq_mul,mul_one] at hn
  rw [h1] at hn
  have hm := intervalIntegral.integral_mono_interval (f:=q) (le_rfl : L ≤ L)
    (by linarith : L ≤ L+(n:ℝ)) (by linarith : L+(n:ℝ) ≤ 2*L)
    (Filter.Eventually.of_forall (fun _ => ENNReal.toReal_nonneg)) (phase_integrable hF hu L (2*L))
  change (∫ z in L..L+(n:ℝ), phaseGain F z) ≤ _ at hm
  rw [hn] at hm
  have hi := period_gain hF hu
  have prod := mul_le_mul hlo hi (by positivity) (by linarith)
  have hsub := intervalIntegral.integral_comp_mul_left (a:=U) (b:=2*U) q ht.ne'
  rw [show τ*(2*U) = 2*L by dsimp [L]; ring,smul_eq_mul] at hsub
  rw [intervalIntegral.integral_div, hsub, le_div_iff₀ hp]
  change _ ≤ τ⁻¹ * (∫ z in L..2*L, phaseGain F z) / 16
  rw [← div_eq_inv_mul, le_div_iff₀ (by norm_num), le_div_iff₀ ht]
  dsimp only [L] at prod ⊢
  nlinarith only [prod,hm]

end
end PermutationStrips.HalfSwap
