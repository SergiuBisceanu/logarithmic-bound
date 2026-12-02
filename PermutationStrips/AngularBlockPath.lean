import PermutationStrips.AngularPathFamily

/-! A shuffle path is a concrete sequence of elementary subdivisions. -/

open MeasureTheory Set
open scoped BigOperators

namespace PermutationStrips.AngularBlock
noncomputable section

inductive Path where
  | seed
  | step (u : ℝ) (hu : 4 ≤ u) (rev : Bool) (inner : Path)

/-- Number of oriented shuffles from the initial square. -/
def Path.depth : Path → ℕ
  | .seed => 0
  | .step _ _ _ p => p.depth+1

def Path.Index : Path → Type
  | .seed => Fin 1
  | .step u _ _ p => (Bool × Fin ⌊u⌋₊) × p.Index

instance Path.fintype : (p : Path) → Fintype p.Index
  | .seed => (inferInstance : Fintype (Fin 1))
  | .step u _ _ p =>
    letI := Path.fintype p
    (inferInstance : Fintype ((Bool × Fin ⌊u⌋₊) × p.Index))

def Path.pattern : (p : Path) → Pattern p.Index
  | .seed => Pattern.equalGrid (n:=1) (by decide) (Equiv.refl _)
  | .step u hu rev p => (Shuffle.orientedPattern u hu rev).insert p.pattern

def shuffleFamily : PathFamily where
  Path := Path
  Index := Path.Index
  finiteIndex := Path.fintype
  pattern := Path.pattern
  depth := Path.depth
  factor := 4
  factor_nonneg := by norm_num
  seed := .seed
  seed_depth := rfl
  seed_card := by simp [Path.Index]

theorem shuffle_hasStep (J : Type*) [Fintype J] : shuffleFamily.HasStep J := by
  intro p t a ht ha active _ U hU hactive
  obtain ⟨rev,u,hu,hgain⟩ := weighted_shell p.pattern t a ht ha active hU hactive
  have hu4 : 4 ≤ u := by linarith [hu.1]
  refine ⟨Path.step u hu4 rev p,rfl,?_,?_,hgain⟩
  · change (Fintype.card ((Bool × Fin ⌊u⌋₊) × p.Index) : ℝ) ≤ _ * (4*U)
    rw [Fintype.card_prod,Nat.cast_mul,mul_comm _ (4*U)]
    exact mul_le_mul_of_nonneg_right (Shuffle.card_children_le (by linarith) hu.2) (Nat.cast_nonneg _)
  · intro j
    have h := Shuffle.insertion_saving p.pattern u hu4 rev (ht j)
    exact sub_nonneg.mp ((div_nonneg ENNReal.toReal_nonneg (by linarith) :
      0 ≤ Shuffle.regularSaving _ _ u).trans h)

/-- The first-moment terminal test for the original two-colour shuffles. -/
theorem exists_path_at_depth {J : Type*} [Fintype J] (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i * radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : Path, p.depth=n ∧ (Fintype.card p.Index : ℝ) ≤ ∏ i ∈ Finset.range n, 4*U i ∧
      ∑ j, a j*(len p.pattern (t j) - envelope n (cut j)) ≤ 0 :=
  exists_path_at_depth_for shuffleFamily (shuffle_hasStep J) t ht cut U hU hc n a ha

/-- The square-budget version of the terminal test. -/
theorem exists_path {J : Type*} [Fintype J] (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i * radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : Path, (Fintype.card p.Index : ℝ) ≤ ∏ i ∈ Finset.range n, 4*U i ∧
      ∑ j, a j*(len p.pattern (t j) - envelope n (cut j)) ≤ 0 := by
  obtain ⟨p,_,hp,hs⟩ := exists_path_at_depth t ht cut U hU hc n a ha
  exact ⟨p,hp,hs⟩

end
end PermutationStrips.AngularBlock
