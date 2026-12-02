import PermutationStrips.HalfSwapEnsemble
import PermutationStrips.HalfSwapLocal
import PermutationStrips.AngularPacking

/-! The finite blocks for the compact construction are packed lists of sliding
paths. Each path is built by repeatedly inserting the previous pattern into a
stationary-blue half-swap. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.HalfSwap
open CompactPlane
noncomputable section

theorem Path.localGeometry (p : Path) : LocalGeometry p.pattern := by
  induction p with
  | seed => exact localGeometry_equalGrid_one
  | step u hu inner ih => exact localGeometry_insert (localGeometry_halfSwap u hu) ih

/-- The constituent patterns in a block are depth-k paths with controlled size. -/
def IsPackedList (k M : ℕ) (Q : FinitePattern) : Prop :=
  ∃ (h : 0 < M) (p : Fin M → Path),
    (∀ i, (p i).depth = k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
    Q = AngularBlock.packedBlock h (fun i => (p i).pattern)

abbrev IsPackedBlock (k : ℕ) := IsPackedList k (128*k)
abbrev IsElementaryBlock (k : ℕ) := IsPackedList k (k^2)

def BlockBounds (w : ℝ → ℝ) (k M : ℕ) (Q : FinitePattern) : Prop :=
  IsPackedList k M Q ∧
  (Fintype.card Q.index : ℝ) ≤ Real.exp (1000*k) ∧
  Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1000/k ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
  LocalGeometry Q.pat ∧ ∀ θ, 0 < Angular.rho θ →
    w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 1000/k

/-- The finite block estimates needed at every stage of the nested construction. -/
def BlockConstructor (count : ℕ → ℕ) : Prop :=
  ∀ {w : ℝ → ℝ}, Measurable w → (∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1) →
    MonotoneOn w (Ioc (0:ℝ) (1/2)) → IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)) →
    (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3 → ∀ k : ℕ, 2 ≤ k →
    ∃ Q : FinitePattern, BlockBounds w k (count k) Q

private theorem from_paths {w : ℝ → ℝ}
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1) {k M : ℕ} (hk : 2 ≤ k) (hm : k ≤ M)
    (hs : (2*M*Real.exp (8*k))^2 ≤ Real.exp (1000*k)) (p : Fin M → Path)
    (hp : ∀ i, (p i).depth = k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k))
    (hmean : ∀ t ∈ Ioo (0:ℝ) 1, w (AngularBlock.radius t) *
      ((∑ i, AngularBlock.len (p i).pattern t)/M) ≤ 201/k) :
    ∃ Q : FinitePattern, BlockBounds w k M Q := by
  have hM : 0 < M := by omega
  let P := fun i => (p i).pattern
  let Q := AngularBlock.packedBlock hM P
  obtain ⟨hc,hd,hwid,hl,hθ⟩ := AngularBlock.packedBlock_bounds hw k M hM P
    (fun i => (p i).localGeometry) (fun i => (hp i).2) hmean
  have hkpos : 0 < (k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hMk : (k:ℝ) ≤ M := by exact_mod_cast hm
  refine ⟨Q,⟨hM,p,hp,rfl⟩,hc.trans hs,hd.trans (add_le_add_left ?_ _),hwid,hl,
    fun θ h => (hθ θ h).trans ?_⟩
  · have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM
    have hd' : (k:ℝ) ≤ 2*(M:ℝ)^2 := by nlinarith [sq_nonneg ((M:ℝ)-1)]
    exact (one_div_le_one_div_of_le hkpos hd').trans
      ((div_le_div_iff_of_pos_right hkpos).mpr (by norm_num))
  · rw [← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right hkpos).mpr (by norm_num)

/-- A list of k squared paths suffices for the compact construction. -/
theorem exists_quadratic_block : BlockConstructor (fun k => k^2) := by
  intro w hm hw hmono hi hI k hk
  obtain ⟨p,hp,hmean⟩ := exists_quadratic_ensemble hm hw hmono hi hI k (by omega)
  apply from_paths hw hk (by nlinarith : k ≤ k^2) _ p hp (by simpa using hmean)
  push_cast
  exact (AngularBlock.quadratic_block_size_le_exp k).trans (Real.exp_le_exp.mpr (by linarith))

/-- The sharper list uses exactly 128k paths, with the same block estimates. -/
theorem exists_block : BlockConstructor (fun k => 128*k) := by
  intro w hm hw hmono hi hI k hk
  obtain ⟨p,hp,hmean⟩ := exists_linear_ensemble hm hw hmono hi hI k (by omega)
  refine from_paths hw hk (by omega : k ≤ 128*k) ?_ p hp ?_
  · push_cast
    have hs := AngularBlock.linear_block_size_le_exp k hk
    calc
      _ = (256*(k:ℝ)*Real.exp (8*k))^2 := by ring
      _ ≤ Real.exp (24*k) := hs
      _ ≤ Real.exp (1000*k) := Real.exp_le_exp.mpr (by linarith)
  · intro t ht
    push_cast
    exact (hmean t ht).trans (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end
end PermutationStrips.HalfSwap
