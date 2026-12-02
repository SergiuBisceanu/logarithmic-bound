import PermutationStrips.HalfSwapPath
import PermutationStrips.AngularBlock

/-! A common linear list of sliding paths controls every interior height. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.HalfSwap
open AngularBlock (PathFamily len radius)
noncomputable section

def slidingFamily : PathFamily where
  Path := Path
  Index := Path.Index
  finiteIndex := Path.fintype
  pattern := Path.pattern
  depth := Path.depth
  factor := 8
  factor_nonneg := by norm_num
  seed := .seed
  seed_depth := rfl
  seed_card := by simp [Path.Index]

theorem sliding_hasStep (J : Type*) [Fintype J] : slidingFamily.HasStep J := by
  intro p t a ht ha active _ U hU hactive
  obtain ⟨u,hu,hgain⟩ := weighted_shell p.pattern t a ht ha active hU
    (fun j hj => by simpa [AngularBlock.radius,mul_comm] using hactive j hj)
  let hu16 := hU.trans hu.1
  refine ⟨Path.step u hu16 p,rfl,?_,?_,hgain⟩
  · change (Fintype.card (Child (⌊u⌋₊-1) × p.Index) : ℝ) ≤ _ * (8*U)
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm _ (8*U)]
    exact mul_le_mul_of_nonneg_right ((shellPattern_card hu16).trans (by linarith [hu.2]))
      (Nat.cast_nonneg _)
  · intro j
    exact sub_nonneg.mp ((div_nonneg ENNReal.toReal_nonneg (by norm_num)).trans
      (shell_saving p.pattern (ht j) hu16))

/-- One depth-n sliding path meets any prescribed nonnegative first-moment test. -/
theorem exists_path_at_depth {J : Type*} [Fintype J] (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i * radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : Path, p.depth=n ∧ (Fintype.card p.Index : ℝ) ≤ ∏ i ∈ Finset.range n, 8*U i ∧
      ∑ j, a j*(len p.pattern (t j) - AngularBlock.envelope n (cut j)) ≤ 0 :=
  AngularBlock.exists_path_at_depth_for slidingFamily (sliding_hasStep J) t ht cut U hU hc n a ha

/-- A quadratic list follows from first moments alone. -/
theorem exists_quadratic_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (k^2) → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(k:ℝ)^2) ≤ 201/k :=
  AngularBlock.exists_quadratic_ensemble_for slidingFamily (by norm_num [slidingFamily]) sliding_hasStep
    hm hw hmono hi hI k hk

/-- Exactly 128k depth-k half-swap paths with the simultaneous angular estimate. -/
theorem exists_linear_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3) (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (128*k) → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(128*(k:ℝ))) ≤ 199/k :=
  AngularBlock.exists_linear_ensemble_for slidingFamily (by norm_num [slidingFamily]) sliding_hasStep
    hm hw hmono hi hI k hk

end
end PermutationStrips.HalfSwap
