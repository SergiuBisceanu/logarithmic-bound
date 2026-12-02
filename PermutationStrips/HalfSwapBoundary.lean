import PermutationStrips.HalfSwapPath
import PermutationStrips.HalfShiftBoundary

/-! The first red strip goes from zero to one half. Its boundary displacement
persists under insertion and forces a diameter excess in the flat packing. -/

open Set
namespace PermutationStrips.HalfSwap
open CompactPlane
noncomputable section

private theorem left_boundary {r : ℝ} {m : ℕ} {hr : 0<r} {hm : 2*m*r<1/2}
    (mpos : 0 < m) {z : ℝ×ℝ} (hz : z ∈ (halfSwapPattern r m hr hm).carrier)
    (hx : z.1=0) : 1/2 ≤ z.2 := by
  obtain ⟨⟨b,a⟩,hi⟩ := mem_iUnion.mp hz
  have x := hi.1.1
  change half b + (ord a:ℝ)*r ≤ z.1 at x
  rw [hx] at x
  have bw : 0 ≤ half b := by cases b <;> norm_num [half]
  have aw : 0 ≤ (ord a:ℝ)*r := by positivity
  have b0 : b=false := by
    cases b
    · rfl
    · change 1/2 + (ord a:ℝ)*r ≤ 0 at x
      linarith
  subst b
  have e : (ord a:ℝ)*r=0 := by linarith
  have h0 : ord a=0 := by exact_mod_cast (mul_eq_zero.mp e).resolve_right hr.ne'
  have move : moving a = true := by
    cases a with
    | inl i => change i.val=0 at h0; simp [moving,h0]
    | inr t => change 2*m=0 at h0; omega
  have y := hi.2.1
  change bottom r (partner (false,a)) ≤ z.2 at y
  simpa [bottom,partner,move,start,h0,half] using y

/-- On the left edge of any nonempty sliding path the other coordinate is
at least one half. -/
theorem path_boundary (p : Path) (hp : 0<p.depth) :
    ∀ z ∈ p.pattern.carrier, z.1=0 → (1/2:ℝ) ≤ z.2 := by
  cases p with
  | seed => exact (Nat.lt_irrefl 0 hp).elim
  | step u hu inner =>
    intro z hz hx
    have hu' : 2 ≤ ⌊u⌋₊ := (Nat.le_floor (by linarith : (2:ℝ) ≤ u))
    exact left_boundary (by omega : 0 < ⌊u⌋₊-1)
      (carrier_insert_subset (shellPattern u hu) inner.pattern hz) hx

/-- A reflected packed block of diameter at most 1+k⁻² requires k/6 slots
per half. Only the first sliding path needs to have positive depth. -/
theorem halfShift_slots_ge {M k : ℕ} (hM : 0<M) (hk : 2≤k) (p : Fin M → Path)
    (hp : 0 < (p ⟨0,hM⟩).depth)
    (hd : let V := ensemble hM fun j => (p j).pattern
          Metric.diam (toEuclidean '' (V.insert (mirrorPattern V)).carrier) ≤ 1+1/(k:ℝ)^2) :
    k ≤ 6*M := by
  let V := ensemble hM fun j => (p j).pattern
  let Q := V.insert (mirrorPattern V)
  have lower := ensemble_diameter_lower hM (fun j => (p j).pattern) (carrier_insert_subset V _)
    (fst_carrier Q) (snd_carrier Q) (Or.inl (path_boundary _ hp))
  exact slots_of_diameter_gap hM hk (lower.trans (pow_le_pow_left₀ Metric.diam_nonneg hd 2))

end
end PermutationStrips.HalfSwap
