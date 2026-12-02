import PermutationStrips.HalfSwapAverage
import PermutationStrips.Pattern
import Mathlib.MeasureTheory.Integral.Prod

/-! Average one actual overlap in radius and height, then select a radius that
pays for the number of intervals it introduces. -/

open Set MeasureTheory
namespace PermutationStrips.HalfSwap
noncomputable section

private def model {ι : Type*} (P : Pattern ι) (t : ℝ) : Set ℝ :=
  ⋃ i, Icc (P.start t i) (P.start t i + P.w i)

private theorem measurable_model {ι : Type*} [Finite ι] (P : Pattern ι) :
    MeasurableSet {z : ℝ × ℝ | z.2 ∈ model P z.1} := by
  have he : {z : ℝ × ℝ | z.2 ∈ model P z.1} =
      ⋃ i, {z : ℝ × ℝ | P.start z.1 i ≤ z.2 ∧ z.2 ≤ P.start z.1 i + P.w i} := by
    ext z; simp [model]
  rw [he]
  apply MeasurableSet.iUnion
  intro i
  exact (measurableSet_le (by unfold Pattern.start projection; fun_prop) measurable_snd).inter
    (measurableSet_le measurable_snd (by unfold Pattern.start projection; fun_prop))

private def shift (t r : ℝ) := min t (1-t)/(2*r)-1

/-- A lower bound for the length saved. The cap only affects its extension
outside the unit range of physical heights. -/
def guaranteed {ι : Type*} (P : Pattern ι) (t r : ℝ) : ℝ :=
  min 1 ((Shuffle.overlap (model P t) (shift t r)).toReal / 8)

theorem guaranteed_eq {ι : Type*} [Finite ι] (P : Pattern ι) {t : ℝ}
    (ht : t ∈ Icc 0 1) (r : ℝ) :
    guaranteed P t r = (Shuffle.overlap (P.sectionAt t) (min t (1-t)/(2*r)-1)).toReal/8 := by
  have he : model P t = P.sectionAt t := (P.sectionAt_eq ht).symm
  have sub : Shuffle.overlap (P.sectionAt t) (shift t r) ≤ volume (Icc (0:ℝ) 1) :=
    measure_mono (fun x hx => P.sectionAt_subset_unit ht hx.1)
  have bd := ENNReal.toReal_mono (by simp : volume (Icc (0:ℝ) 1) ≠ ⊤) sub
  simp at bd
  unfold guaranteed
  rw [he,min_eq_right (by linarith)]
  rfl

private theorem guaranteed_meas {ι : Type*} [Finite ι] (P : Pattern ι) :
    Measurable (Function.uncurry (guaranteed P)) := by
  let V := {z : ℝ × ℝ | z.2 ∈ model P z.1}
  have hV : MeasurableSet V := measurable_model P
  let A := {z : (ℝ × ℝ) × ℝ | (z.1.1,z.2) ∈ V ∧ (z.1.1,z.2+shift z.1.1 z.1.2) ∈ V}
  have hA : MeasurableSet A := by
    exact (hV.preimage (by fun_prop)).inter (hV.preimage (by unfold shift; fun_prop))
  have ho : Measurable (fun z : ℝ × ℝ => Shuffle.overlap (model P z.1) (shift z.1 z.2)) :=
    measurable_measure_prodMk_left hA
  exact measurable_const.min (ho.ennreal_toReal.div_const 8)

private theorem guaranteed_range {ι : Type*} (P : Pattern ι) (t r : ℝ) :
    0 ≤ guaranteed P t r ∧ guaranteed P t r ≤ 1 :=
  ⟨le_min zero_le_one (div_nonneg ENNReal.toReal_nonneg (by norm_num)),min_le_left ..⟩

private abbrev J := Icc (0:ℝ) 1
private abbrev D := Ioc (0:ℝ) (1/4)

private def weightedGain {ι : Type*} (P : Pattern ι) (t r : ℝ) :=
  (1 / Real.sqrt r) * guaranteed P t r

private theorem gain_integrable {ι : Type*} [Finite ι] (P : Pattern ι)
    (hd : IntegrableOn (fun r : ℝ => 1 / Real.sqrt r) D) :
    Integrable (Function.uncurry (weightedGain P)) ((volume.restrict J).prod (volume.restrict D)) := by
  letI : IsFiniteMeasure (volume.restrict J) := ⟨by simp⟩
  apply (hd.comp_snd (volume.restrict J)).mono'
  · exact ((measurable_const.div (Real.continuous_sqrt.measurable.comp measurable_snd)).mul
      (guaranteed_meas P)).aestronglyMeasurable
  · filter_upwards with z
    change ‖1 / Real.sqrt z.2 * guaranteed P z.1 z.2‖ ≤ 1 / Real.sqrt z.2
    have h : 0 ≤ 1 / Real.sqrt z.2 := by positivity
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h (guaranteed_range ..).1)]
    exact mul_le_of_le_one_right h (guaranteed_range ..).2

/-- A common radius whose integrated gain pays a logarithmic price. The
height energy and the integrability of the price are scalar inputs. -/
theorem exists_radius {ι : Type*} [Finite ι] (P : Pattern ι) (hA : 0 < P.area)
    (price : ℝ → ℝ) (hd : IntegrableOn (fun r : ℝ => 1 / Real.sqrt r) D)
    (hp : IntegrableOn (fun r : ℝ => (1 / Real.sqrt r) * price r) D)
    (hp0 : ∀ r ∈ D, 0 ≤ price r)
    (hE : P.area ^ 2 ≤ 4 * ∫ t in J,
      Real.sqrt (min t (1-t)) * (volume.real (P.sectionAt t)) ^ 2) :
    ∃ r ∈ Ioo (0:ℝ) (1/4),
      P.area ^ 2 * price r ≤
        (512 * (1 + ∫ x in D, (1 / Real.sqrt x) * price x)) *
          ∫ t in J, guaranteed P t r := by
  let G := weightedGain P
  let E := fun t => Real.sqrt (min t (1-t)) * (volume.real (P.sectionAt t)) ^ 2
  let K := ∫ r in D, (1 / Real.sqrt r) * price r
  let C := 512*(1+K)
  have hK : 0 ≤ K := setIntegral_nonneg measurableSet_Ioc fun r hr =>
    mul_nonneg (by positivity) (hp0 r hr)
  have hC : 0 < C := by dsimp [C]; linarith
  have intG := gain_integrable P hd
  have hEI : IntegrableOn E J := by
    let l := J.indicator (fun t => volume.real (P.sectionAt t))
    have hm : Measurable l := P.measurable_length_Icc_indicator
    have hi : IntegrableOn (fun t : ℝ => Real.sqrt (min t (1-t)) * l t ^ 2) J := by
      apply IntegrableOn.of_bound measure_Icc_lt_top (by fun_prop) 1
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with t ht
      have hh := P.section_length_le_one ht
      have hs : Real.sqrt (min t (1-t)) ≤ 1 := by
        simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt ((min_le_left t (1-t)).trans ht.2)
      dsimp [l]
      rw [indicator_of_mem ht,abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (sq_nonneg _) hs).trans (pow_le_one₀ measureReal_nonneg hh)
    exact hi.congr_fun (fun t ht => by simp [E,l,indicator_of_mem ht]) measurableSet_Icc
  have he (t : ℝ) (ht : t ∈ J) : E t / 64 ≤ ∫ r in D, G t r := by
    have hn : 0 ≤ min t (1-t) := le_min ht.1 (by linarith [ht.2])
    by_cases hz : 0 < min t (1-t)
    · have hhalf : min t (1-t) ≤ 1/2 := by rcases le_total t (1-t) with h|h <;> simp [h] <;> linarith
      have h := weighted_overlap (P.measurableSet_sectionAt ht) (P.sectionAt_subset_unit ht) hz hhalf
      convert h using 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp [G,weightedGain]
      rw [guaranteed_eq _ ht]
    · have zero := le_antisymm (le_of_not_gt hz) hn
      simp only [E,zero,Real.sqrt_zero,zero_mul,zero_div]
      exact integral_nonneg (fun r => mul_nonneg (by positivity) (guaranteed_range P t r).1)
  have avg : P.area ^ 2 / 256 ≤ ∫ r in D, ∫ t in J, G t r := by
    calc
      _ ≤ (∫ t in J, E t) / 64 := by change _ ≤ 4 * ∫ t in J, E t at hE; linarith
      _ = ∫ t in J, E t / 64 := (integral_div ..).symm
      _ ≤ ∫ t in J, ∫ r in D, G t r :=
        setIntegral_mono_on (hEI.div_const _) intG.integral_prod_left measurableSet_Icc he
      _ = _ := integral_integral_swap intG
  by_contra! no
  have point : ∀ᵐ r ∂volume.restrict D,
      C * (∫ t in J, G t r) ≤ P.area^2 * ((1 / Real.sqrt r) * price r) := by
    rw [show volume.restrict D = volume.restrict (Ioo (0:ℝ) (1/4)) from
      restrict_Ioo_eq_restrict_Ioc.symm]
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
    have bad : C * (∫ t in J, guaranteed P t r) ≤ P.area^2 * price r := (no r hr).le
    have hp' : 0 ≤ 1 / Real.sqrt r := by positivity
    change C * (∫ t in J, (1 / Real.sqrt r)*guaranteed P t r) ≤ _
    rw [integral_const_mul]
    calc
      _ = (1 / Real.sqrt r) * (C * ∫ t in J, guaranteed P t r) := by ring
      _ ≤ (1 / Real.sqrt r) * (P.area^2 * price r) := mul_le_mul_of_nonneg_left bad hp'
      _ = _ := by ring
  have upper := integral_mono_ae (intG.integral_prod_right.const_mul C) (hp.const_mul (P.area^2)) point
  rw [integral_const_mul, integral_const_mul] at upper
  change _ ≤ P.area^2*K at upper
  have hx := (mul_le_mul_of_nonneg_left avg hC.le).trans upper
  dsimp [C] at hx
  nlinarith [sq_pos_of_pos hA, mul_nonneg (sq_nonneg P.area) hK]

end
end PermutationStrips.HalfSwap
