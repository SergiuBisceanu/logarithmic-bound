import PermutationStrips.HalfSwapNeighbors
import PermutationStrips.HalfSwapShell
import Mathlib.MeasureTheory.Integral.Average

/-! Choose the stationary blue neighbour nearest the moving red strip at a
fixed height. The choice repeats whenever the relative phase gains one. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.HalfSwap
noncomputable section

private theorem slot_bounds {u : ℝ} (hu : 16 ≤ u) :
    u-2 < ((⌊u⌋₊-1 : ℕ):ℝ) ∧ ((⌊u⌋₊-1 : ℕ):ℝ) ≤ u-1 := by
  have h : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
  rw [Nat.cast_sub h, Nat.cast_one]
  constructor <;> linarith [Nat.floor_le (by linarith : 0 ≤ u),Nat.lt_floor_add_one u]

private theorem shell_fit {u : ℝ} (hu : 16 ≤ u) :
    2*((⌊u⌋₊-1 : ℕ):ℝ)*(1/(4*u)) < 1/2 := by
  rw [mul_one_div]
  apply (div_lt_iff₀ (by linarith)).2
  linarith [(slot_bounds hu).2]

/-- At scale `u` leave one residual interval in each half, including at integer scales. -/
def shellPattern (u : ℝ) (hu : 16 ≤ u) : Pattern (Child (⌊u⌋₊-1)) :=
  halfSwapPattern (1/(4*u)) (⌊u⌋₊-1) (by apply one_div_pos.mpr; linarith) (shell_fit hu)

theorem shellPattern_card {u : ℝ} (hu : 16 ≤ u) :
    (Fintype.card (Child (⌊u⌋₊-1)) : ℝ) ≤ 4*u := by
  rw [card_children]; push_cast
  linarith [(slot_bounds hu).2]

/-- The periodic phase gain is paid by disjoint actual pairs at every height. -/
theorem shell_saving {ι : Type*} [Finite ι] (P : Pattern ι) {t u : ℝ}
    (ht : t ∈ Icc 0 1) (hu : 16 ≤ u) :
    phaseGain (P.sectionAt t) (min t (1-t)*u)/16 ≤
      volume.real (P.sectionAt t)-volume.real (((shellPattern u hu).insert P).sectionAt t) := by
  let τ := min t (1-t)
  let m := ⌊u⌋₊-1
  let h := ⌊τ*u⌋₊
  have up : 0 < u := by linarith
  have z₀ : 0 ≤ τ*u := mul_nonneg (le_min ht.1 (by linarith [ht.2])) up.le
  have τb : τ ≤ 1/2 := by dsimp [τ]; rcases le_total t (1-t) with e|e <;> simp [e] <;> linarith
  have hb : (h:ℝ) ≤ (1/2)*u := (Nat.floor_le z₀).trans (mul_le_mul_of_nonneg_right τb up.le)
  have mb : u-2 < (m:ℝ) := (slot_bounds hu).1
  have hh : h ≤ m := by exact_mod_cast (show (h:ℝ) ≤ (m:ℝ) by linarith)
  have width : 1/16 ≤ ((m-h:ℕ):ℝ)*(1/(4*u)) := by
    rw [Nat.cast_sub hh,mul_one_div]
    exact (le_div_iff₀ (by linarith)).2 (by linarith)
  have eqs : τ/(2*(1/(4*u)))-(2*(h:ℝ)+1) = 2*Int.fract (τ*u)-1 := by
    dsimp only [h,Int.fract]
    rw [← natCast_floor_eq_intCast_floor z₀]
    field_simp [up.ne']
    ring
  have save := insertion_saving_shifted P (1/(4*u)) m (by positivity) (shell_fit hu) h hh ht
  change _ * (Shuffle.overlap (P.sectionAt t) (τ/(2*(1/(4*u)))-(2*(h:ℝ)+1))).toReal ≤ _ at save
  rw [eqs] at save
  calc
    _ = (1/16)*phaseGain (P.sectionAt t) (τ*u) := by dsimp only [τ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right width ENNReal.toReal_nonneg).trans save

/-- One actual half-swap pays simultaneously for all the active heights in a
finite weighted test. The orientation is already built into the pattern. -/
theorem weighted_shell {ι J : Type*} [Finite ι] [Fintype J] (P : Pattern ι)
    (t a : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1) (ha : ∀ j, 0 ≤ a j)
    (active : J → Prop) [DecidablePred active] {U : ℝ} (hU : 16 ≤ U)
    (hactive : ∀ j, active j → 8 ≤ min (t j) (1-t j)*U) :
    ∃ u, ∃ hu : u ∈ Icc U (2*U),
      let Q := (shellPattern u (hU.trans hu.1)).insert P
      ∑ j, a j*(if active j then (volume.real (P.sectionAt (t j)))^2/128 else 0) ≤
        ∑ j, a j*(volume.real (P.sectionAt (t j))-volume.real (Q.sectionAt (t j))) := by
  classical
  let K := Icc U (2*U)
  let τ j := min (t j) (1-t j)
  let F j := P.sectionAt (t j)
  let g j (u : ℝ) := phaseGain (F j) (τ j*u)/16
  have hp : 0 < U := by linarith
  have gn j u : 0 ≤ g j u := div_nonneg ENNReal.toReal_nonneg (by norm_num)
  have gi j : IntegrableOn (g j) K := by
    have hm : Measurable (g j) := ((measurable_phaseGain (P.measurableSet_sectionAt (ht j))).comp
      (measurable_const.mul measurable_id)).div_const 16
    apply IntegrableOn.of_bound measure_Icc_lt_top hm.aestronglyMeasurable 1
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_of_nonneg (gn j u)]
    dsimp only [g,F]
    linarith [phaseGain_le_one (P.sectionAt_subset_unit (ht j)) (τ j*u)]
  let b j := if active j then (volume.real (F j))^2/128 else 0
  have target j : b j*U ≤ ∫ u in K, g j u := by
    by_cases hj : active j
    · have hL : 8 ≤ τ j*U := hactive j hj
      have hτ : 0 < τ j := pos_of_mul_pos_left (by linarith : 0 < τ j*U) hp.le
      have hh := phase_shell_average (P.measurableSet_sectionAt (ht j)) (P.sectionAt_subset_unit (ht j)) hτ hL
      rw [intervalIntegral.integral_of_le (by linarith),restrict_Ioc_eq_restrict_Icc] at hh
      simpa only [b,if_pos hj] using (le_div_iff₀ hp).mp hh
    · simpa only [b,if_neg hj,zero_mul] using (integral_nonneg (μ:=volume.restrict K) (gn j))
  let G (u : ℝ) := ∑ j, a j*g j u
  have hG : IntegrableOn G K := integrable_finset_sum _ fun j _ => (gi j).const_mul (a j)
  have total : (∑ j, a j*b j)*U ≤ ∫ u in K, G u := by
    unfold G
    rw [integral_finset_sum (f:=fun j u => a j*g j u) _ (fun j _ => (gi j).const_mul (a j)),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (target j) (ha j)
  have volK : volume.real K = U := by rw [Real.volume_real_Icc_of_le (by linarith : U ≤ 2*U)]; ring
  obtain ⟨u,hu,huG⟩ := exists_setAverage_le (μ:=volume) (s:=K)
    (by intro h; rw [measureReal_def,h,ENNReal.toReal_zero] at volK; linarith) measure_Icc_lt_top.ne hG
  rw [setAverage_eq,volK,smul_eq_mul,← div_eq_inv_mul] at huG
  refine ⟨u,hu,(((le_div_iff₀ hp).mpr total).trans huG).trans (Finset.sum_le_sum fun j _ => ?_)⟩
  exact mul_le_mul_of_nonneg_left (shell_saving P (ht j) (hU.trans hu.1)) (ha j)

end
end PermutationStrips.HalfSwap
