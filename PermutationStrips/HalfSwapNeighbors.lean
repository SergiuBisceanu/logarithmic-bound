import PermutationStrips.HalfSwapGeometry

/-! At any displacement the moving reds can meet fresh fixed blues. Pair the
first m-h reds with the last m-h blues; the h strips left at each edge need
only their individual lengths. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.HalfSwap
noncomputable section

private theorem family_bound (n : ℕ) (s : Fin n → Set ℝ) (b : ℝ)
    (hb : ∀ i, volume.real (s i) ≤ b) : volume.real (⋃ i, s i) ≤ n*b := by
  refine (measureReal_iUnion_fintype_le s).trans ?_
  calc
    ∑ i, volume.real (s i) ≤ ∑ _i : Fin n, b := Finset.sum_le_sum (fun i _ => hb i)
    _ = _ := by simp

private theorem shifted_section_gain {F : Set ℝ} (hF : IsCompact F) {r : ℝ} (hr : 0<r)
    {m h : ℕ} (hh : h ≤ m) (hm : 2*(m:ℝ)*r ≤ 1/2) (t : ℝ) :
    ((m-h:ℕ):ℝ)*r*(Shuffle.overlap F (min t (1-t)/(2*r)-(2*(h:ℝ)+1))).toReal ≤
      volume.real F - volume.real (sectionSlice r m t F) := by
  let τ := min t (1-t)
  let L := volume.real F
  let H := (Shuffle.overlap F (τ/(2*r)-(2*(h:ℝ)+1))).toReal
  let R (i : ℕ) := copy (2*i*r+τ/2) r F
  let B (i : ℕ) := copy (2*i*r+r) r F
  let C (i : ℕ) := copy (2*i*r+(1-τ)/2) r F ∪ copy (2*i*r+1/2+r) r F
  let w := 1/2-2*m*r
  let T := copy (2*m*r) w F ∪ copy (1/2+2*m*r) w F
  let P := ⋃ i : Fin (m-h), R i ∪ B (i+h)
  let E := ⋃ i : Fin h, R (m-h+i) ∪ B i
  let A := ⋃ i : Fin m, C i
  have covered : sectionSlice r m t F ⊆ ((P ∪ E) ∪ A) ∪ T := by
    rintro z (hreg|htail)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hreg
      change z ∈ (R i ∪ B i) ∪ C i at hi
      rcases hi with (hR|hB)|hC
      · by_cases hi : i.val < m-h
        · exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨i,hi⟩,Or.inl hR⟩)))
        · let j : Fin h := ⟨i.val-(m-h),by have := i.isLt; omega⟩
          have hj : m-h+j.val=i.val := by dsimp [j]; omega
          exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨j,Or.inl (hj.symm ▸ hR)⟩)))
      · by_cases hi : i.val < h
        · exact Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,Or.inr hB⟩)))
        · let j : Fin (m-h) := ⟨i.val-h,by have := i.isLt; omega⟩
          have hj : j.val+h=i.val := by dsimp [j]; omega
          exact Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨j,Or.inr (hj.symm ▸ hB)⟩)))
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hC⟩))
    · exact Or.inr htail
  have hc : IsCompact (((P ∪ E) ∪ A) ∪ T) := by
    exact (((isCompact_iUnion fun _ => (compact_copy hF _ _).union (compact_copy hF _ _)).union
      (isCompact_iUnion fun _ => (compact_copy hF _ _).union (compact_copy hF _ _))).union
      (isCompact_iUnion fun _ => (compact_copy hF _ _).union (compact_copy hF _ _))).union
      ((compact_copy hF _ _).union (compact_copy hF _ _))
  have pairs : volume.real P ≤ ((m-h:ℕ):ℝ)*(2*r*L-r*H) := by
    apply family_bound; intro i
    have sep : ((2*(i:ℕ)*r+τ/2)-(2*((i.val+h:ℕ):ℝ)*r+r))/r = τ/(2*r)-(2*(h:ℝ)+1) := by
      push_cast; field_simp; ring
    have hp := pair_length hF (2*(i:ℕ)*r+τ/2) (2*((i.val+h:ℕ):ℝ)*r+r) hr
    rw [sep] at hp
    change volume.real (R i ∪ B (i.val+h)) + r*H = 2*r*L at hp
    linarith
  have two (a b : ℝ) {v : ℝ} (hv : 0 ≤ v) : volume.real (copy a v F ∪ copy b v F) ≤ 2*v*L := by
    have hu := measureReal_union_le (μ:=volume) (copy a v F) (copy b v F)
    rw [length_copy F a hv,length_copy F b hv] at hu
    dsimp [L]; linarith
  have edges : volume.real E ≤ (h:ℝ)*(2*r*L) := family_bound _ _ _ (fun _ => two _ _ hr.le)
  have other : volume.real A ≤ (m:ℝ)*(2*r*L) := family_bound _ _ _ (fun _ => two _ _ hr.le)
  have tail : volume.real T ≤ 2*w*L := two _ _ (sub_nonneg.mpr hm)
  have hs := measureReal_mono (μ:=volume) covered hc.measure_lt_top.ne
  have hpe := measureReal_union_le (μ:=volume) P E
  have hpea := measureReal_union_le (μ:=volume) (P∪E) A
  have hall := measureReal_union_le (μ:=volume) ((P∪E)∪ A) T
  change ((m-h:ℕ):ℝ)*r*H ≤ L-volume.real (sectionSlice r m t F)
  rw [Nat.cast_sub hh] at pairs ⊢
  dsimp only [w] at tail
  linarith only [hs,hpe,hpea,hall,pairs,edges,other,tail]

/-- The regular red/blue pairs h places apart save the overlap at their common
relative shift, for the actual section of the inserted pattern. -/
theorem insertion_saving_shifted {ι : Type*} [Finite ι] (P : Pattern ι)
    (r : ℝ) (m : ℕ) (hr : 0<r) (hm : 2*m*r<1/2) (h : ℕ) (hh : h ≤ m)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((m-h:ℕ):ℝ)*r*(Shuffle.overlap (P.sectionAt t)
      (min t (1-t)/(2*r)-(2*(h:ℝ)+1))).toReal ≤
      volume.real (P.sectionAt t)-volume.real (((halfSwapPattern r m hr hm).insert P).sectionAt t) := by
  have hc := P.isCompact_sectionAt ht
  exact (shifted_section_gain hc hr hh hm.le t).trans (sub_le_sub_left (measureReal_mono
    (insertion_subset P r m hr hm ht) (section_compact hc r m t).measure_lt_top.ne) _)

end
end PermutationStrips.HalfSwap
