import PermutationStrips.HalfSwapGeometry
import PermutationStrips.HalfSwapSelection
import PermutationStrips.HalfSwapBudget
import PermutationStrips.CappedArea
import PermutationStrips.FiniteUpper

/-! The half-swap upper bound. An individual radius pays for the increase
in the logarithm of the number of strips. Iterating and rounding to the
prescribed equal grid proves the permutation estimate. -/

namespace PermutationStrips.HalfSwap

open Set MeasureTheory FiniteUpper

noncomputable section

private theorem slots {r : ℝ} (hr : 0 < r) (hu : r < 1 / 4) :
    ∃ m : ℕ, 1 / 8 ≤ (m : ℝ) * r ∧ 2 * m * r < 1 / 2 := by
  by_cases h : 1 / 8 ≤ r
  · exact ⟨1, by simpa using h, by push_cast; linarith⟩
  let m := ⌈1 / (8 * r)⌉₊
  have hlo : 1 / (8 * r) ≤ (m : ℝ) := Nat.le_ceil _
  have hhi : (m : ℝ) < 1 / (8 * r) + 1 := Nat.ceil_lt_add_one (by positivity)
  have he : (1 / (8 * r)) * r = 1 / 8 := by field_simp [hr.ne']
  have h1 := mul_le_mul_of_nonneg_right hlo hr.le
  have h2 := mul_lt_mul_of_pos_right hhi hr
  rw [he] at h1
  rw [add_mul, he, one_mul] at h2
  exact ⟨m, h1, by linarith⟩

private theorem price_one {r : ℝ} (hr : 0 < r) (hu : r ≤ 1 / 4) :
    1 ≤ HalfSwapBudget.price r := by
  have h : 1 ≤ 2 / r := (le_div_iff₀ hr).2 (by linarith)
  exact le_add_of_nonneg_right (Real.log_nonneg h)

private def stepCost : ℝ := 512 * (1 + ∫ r in Ioc (0:ℝ) (1/4),
  (1 / Real.sqrt r) * HalfSwapBudget.price r)

private theorem stepCost_pos : 0 < stepCost := by
  have h : 0 ≤ ∫ r in Ioc (0:ℝ) (1/4), (1 / Real.sqrt r) * HalfSwapBudget.price r :=
    setIntegral_nonneg measurableSet_Ioc fun r hr =>
      mul_nonneg (by positivity) (zero_le_one.trans (price_one hr.1 hr.2))
  dsimp only [stepCost]
  linarith

private theorem length_int {ι : Type*} [Finite ι] (P : Pattern ι) :
    IntegrableOn (fun t => volume.real (P.sectionAt t)) (Icc (0:ℝ) 1) := by
  rw [integrableOn_Icc_iff_integrableOn_Ioc]
  exact P.intervalIntegrable_length.1

private theorem area_eq_set {ι : Type*} (P : Pattern ι) :
    P.area = ∫ t in Icc (0:ℝ) 1, volume.real (P.sectionAt t) := by
  simp only [Pattern.area,intervalIntegral.integral_of_le zero_le_one,restrict_Ioc_eq_restrict_Icc]

private theorem area_gain {ι : Type*} [Finite ι] (P : Pattern ι)
    (r : ℝ) (m : ℕ) (hr : 0 < r) (hm : 2 * m * r < 1 / 2)
    (hlo : 1 / 8 ≤ (m : ℝ) * r) :
    (∫ t in Icc (0:ℝ) 1, guaranteed P t r) ≤ P.area-((halfSwapPattern r m hr hm).insert P).area := by
  let Q := (halfSwapPattern r m hr hm).insert P
  rw [area_eq_set P, area_eq_set Q, ← integral_sub (length_int P) (length_int Q)]
  refine integral_mono_of_nonneg ?_ ((length_int P).sub (length_int Q)) ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [guaranteed_eq P ht]
    positivity
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with t ht
    rw [guaranteed_eq P ht]
    have h := mul_le_mul_of_nonneg_right hlo
      (ENNReal.toReal_nonneg (a := Shuffle.overlap (P.sectionAt t) (min t (1-t)/(2*r)-1)))
    calc
      _ ≤ (m:ℝ)*r*(Shuffle.overlap (P.sectionAt t) (min t (1-t)/(2*r)-1)).toReal := by linarith
      _ ≤ _ := insertion_saving P r m hr hm ht

private theorem step (s : State) (hA : 0 < s.pattern.area) :
    ∃ (t : State) (d : ℝ), 1 ≤ d ∧ t.logSize ≤ s.logSize+d ∧
      s.pattern.area^2*d ≤ stepCost*(s.pattern.area-t.pattern.area) := by
  letI := s.enum
  let P := s.pattern
  have energy := HalfSwapBudget.weighted_height (length_int P) (fun t ht => by
    rw [abs_of_nonneg measureReal_nonneg]
    exact P.section_length_le_one ht)
  rw [← area_eq_set P] at energy
  obtain ⟨r, hr, hsave⟩ := exists_radius P hA HalfSwapBudget.price HalfSwapBudget.density_integrable
    HalfSwapBudget.price_integrable (fun _ hx => zero_le_one.trans (price_one hx.1 hx.2)) energy
  obtain ⟨m, hlo, hm⟩ := slots hr.1 hr.2
  let Q := (halfSwapPattern r m hr.1 hm).insert P
  let t : State := ⟨_, inferInstance, Q⟩
  refine ⟨t, HalfSwapBudget.price r, price_one hr.1 hr.2.le, ?_, ?_⟩
  · let n := @Fintype.card s.index s.enum
    have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos_iff.mpr (pattern_nonempty P)
    have hM : (0 : ℝ) < 4 * (m : ℝ)+2 := by positivity
    have he : t.logSize = Real.log ((4*(m:ℝ)+2)*(n:ℝ)) := by
      change Real.log (Fintype.card (Child m × s.index) : ℝ) = _
      rw [Fintype.card_prod (Child m) s.index, card_children m]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, n]
    have hcard : 4 * (m : ℝ)+2 ≤ 2/r := by
      apply (le_div_iff₀ hr.1).2
      nlinarith [hr.2]
    have hlog := Real.log_le_log hM hcard
    rw [he, Real.log_mul hM.ne' hn.ne']
    change _ ≤ Real.log (n:ℝ) + (1+Real.log (2/r))
    linarith
  · exact hsave.trans (mul_le_mul_of_nonneg_left (area_gain P r m hr.1 hm hlo) stepCost_pos.le)

/-- Every equal grid admits a permutation of area O(1/log n), by iterating the half-swap. -/
theorem permutation_upper : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    ∃ σ : Equiv.Perm (Fin n), Crossings.permutationArea σ ≤ C / Real.log n := by
  apply permutation_upper_of_budget (B := 4 * stepCost) (mul_pos (by norm_num) stepCost_pos)
  intro k hk
  let base : State := ⟨Fin 1, inferInstance, Pattern.equalGrid (n := 1) (by decide) (Equiv.refl _)⟩
  have init : base.logSize = 0 := by simp [base, State.logSize]
  have hnn (s : State) : 0 ≤ s.pattern.area := by
    rw [area_eq_set]
    exact integral_nonneg fun _ => measureReal_nonneg
  have hε : 0 < 1 / k := by positivity
  obtain ⟨s, ha, hN⟩ := CappedArea.reach (fun s : State => s.pattern.area) State.logSize base
    hnn init stepCost_pos hε (fun s hs => step s (hε.trans hs))
  exact ⟨s, ha, by simpa [div_eq_mul_inv] using hN⟩

end
end PermutationStrips.HalfSwap
