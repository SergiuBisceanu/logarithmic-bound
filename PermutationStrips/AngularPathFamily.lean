import PermutationStrips.AngularBlockStep

/-! The angular selection argument uses only the length saved at a step and the
number of children it creates. Both strip constructions have these properties. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.AngularBlock
noncomputable section

structure PathFamily where
  Path : Type
  Index : Path → Type
  finiteIndex : (p : Path) → Fintype (Index p)
  pattern : (p : Path) → Pattern (Index p)
  depth : Path → ℕ
  factor : ℝ
  factor_nonneg : 0 ≤ factor
  seed : Path
  seed_depth : depth seed = 0
  seed_card : @Fintype.card (Index seed) (finiteIndex seed) = 1

attribute [instance] PathFamily.finiteIndex

/-- An allowed step reduces a finite weighted test, never lengthens a section,
and multiplies the number of squares by at most the stated factor times U. -/
def PathFamily.HasStep (F : PathFamily) (J : Type*) [Fintype J] : Prop :=
  ∀ (p : F.Path) (t a : J → ℝ), (∀ j, t j ∈ Icc 0 1) → (∀ j, 0 ≤ a j) →
    ∀ (active : J → Prop) [DecidablePred active] {U : ℝ}, 16 ≤ U →
    (∀ j, active j → 8 ≤ U * radius (t j)) →
    ∃ q : F.Path, F.depth q = F.depth p + 1 ∧
      (Fintype.card (F.Index q) : ℝ) ≤ (Fintype.card (F.Index p) : ℝ) * (F.factor * U) ∧
      (∀ j, len (F.pattern q) (t j) ≤ len (F.pattern p) (t j)) ∧
      ∑ j, a j * (if active j then (len (F.pattern p) (t j))^2/128 else 0) ≤
        ∑ j, a j * (len (F.pattern p) (t j) - len (F.pattern q) (t j))

def envelope (i c : ℕ) : ℝ := 128/(128+(min i c : ℕ))

theorem envelope_bounds (i c : ℕ) : envelope i c ∈ Icc 0 1 := by
  unfold envelope
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    simp

theorem envelope_step (i c : ℕ) :
    envelope i c - (if i<c then (envelope i c)^2/128 else 0) ≤ envelope (i+1) c := by
  by_cases h : i<c
  · have h' : i+1 ≤ c := by omega
    simp only [h, if_pos, envelope, min_eq_left h.le, min_eq_left h', Nat.cast_add, Nat.cast_one]
    have hc : 0 < 128 + (i:ℝ) := by positivity
    have hc' : 0 < 128 + ((i:ℝ)+1) := by positivity
    field_simp
    nlinarith
  · have h' : c ≤ i := by omega
    simp [h,envelope,min_eq_right h',min_eq_right (Nat.le_succ_of_le h')]

/-- For any terminal test, a single actual subdivision path beats the scalar envelope
in weighted sum. Its complexity is bounded uniformly, independently of the test. -/
theorem exists_path_at_depth_for {J : Type*} [Fintype J] (F : PathFamily) (chooseStep : F.HasStep J) (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i * radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : F.Path, F.depth p=n ∧ (Fintype.card (F.Index p) : ℝ) ≤ ∏ i ∈ Finset.range n, F.factor*U i ∧
      ∑ j, a j*(len (F.pattern p) (t j) - envelope n (cut j)) ≤ 0 := by
  classical
  induction n generalizing a with
  | zero =>
    refine ⟨F.seed,F.seed_depth,by simp [F.seed_card],?_⟩
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (ha j)
    simpa [envelope] using sub_nonpos.mpr ((F.pattern F.seed).section_length_le_one (ht j))
  | succ n ih =>
    let b := fun j => if n<cut j then 1-2*envelope n (cut j)/128 else 1
    have hb (j) : 0 ≤ b j := by
      dsimp [b]; split_ifs <;> linarith [(envelope_bounds n (cut j)).2]
    obtain ⟨p,hd,hp,hs⟩ := ih (fun j => a j*b j) (fun j => mul_nonneg (ha j) (hb j))
    obtain ⟨p',hd',hcount',_,hstep⟩ := chooseStep p t a ht ha (fun j => n<cut j) (hU n) (hc n)
    refine ⟨p',hd'.trans (congrArg (· + 1) hd),?_,?_⟩
    · rw [Finset.prod_range_succ]
      exact hcount'.trans (mul_le_mul_of_nonneg_right hp
        (mul_nonneg F.factor_nonneg (by linarith [hU n])))
    · let x := fun j => len (F.pattern p) (t j)
      let y := fun j => len (F.pattern p') (t j)
      let f := fun j => envelope n (cut j)
      let f' := fun j => envelope (n+1) (cut j)
      let g := fun j => if n<cut j then (x j)^2/128 else 0
      change ∑ j, a j*g j ≤ ∑ j, a j*(x j-y j) at hstep
      change ∑ j, (a j*b j)*(x j-f j) ≤ 0 at hs
      have point (j) : (x j - f' j) - g j ≤ b j*(x j-f j) := by
        have denom := envelope_step n (cut j)
        change f j - (if n<cut j then (f j)^2/128 else 0) ≤ f' j at denom
        dsimp only [g,b]
        split_ifs with h
        · rw [if_pos h] at denom
          change _ ≤ (1-2*f j/128)*(x j-f j)
          nlinarith [sq_nonneg (x j-f j)]
        · rw [if_neg h] at denom
          linarith
      have bound := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (point j) (ha j))
      simp only [mul_sub,Finset.sum_sub_distrib,mul_assoc] at hstep hs bound ⊢
      change ∑ j, a j*y j - ∑ j, a j*f' j ≤ 0
      linarith


end
end PermutationStrips.AngularBlock
