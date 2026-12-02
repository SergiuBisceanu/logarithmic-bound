import PermutationStrips.HalfSwapAngular
import PermutationStrips.AngularBlockMesh
import PermutationStrips.InsertionLoss
import PermutationStrips.CompactPlane

/-! When a red strip travels an integral number of red-blue pairs, it lands on
another red interval. Only the ends of the two rows can then be uncovered. -/

open Set MeasureTheory
namespace PermutationStrips.HalfSwap
noncomputable section

private theorem regular_position {m : ℕ} {r : ℝ} (hr : 0 < r) (hm : 2*m*r < 1/2)
    (b : Bool) (j : Fin (2*m)) (hj : j.val % 2 = 0) (t : ℝ) :
    (halfSwapPattern r m hr hm).start t (b,.inl j) =
      half b + (j.val:ℝ)*r + (if b then -t/2 else t/2) := by
  cases b <;> simp [Pattern.start,projection,halfSwapPattern,bottom,half,start,ord,partner,moving,hj] <;> ring

private theorem aligned_cover {m : ℕ} {r : ℝ} (hr : 0 < r) (hm : 2*m*r < 1/2)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 1) (move : t/2 = 2*(n:ℝ)*r) :
    let A := halfSwapPattern r m hr hm
    Ioc (0:ℝ) 1 ⊆ (A.sectionAt t ∪ Icc 0 (t/2)) ∪
      Icc (1/2+2*m*r-t/2) (1/2+2*m*r) := by
  intro A x hx
  obtain ⟨⟨b,a⟩,h⟩ := mem_iUnion.mp (A.x_cover.symm ▸ hx)
  have keep (c : Child m) (hc : A.start t c ≤ x ∧ x ≤ A.start t c + A.w c) :
      x ∈ A.sectionAt t := (A.sectionAt_eq ht).symm ▸ mem_iUnion.mpr ⟨c,hc⟩
  by_cases red : moving a = true
  · rcases a with j|e
    · have he : j.val % 2 = 0 := by simpa [moving] using red
      change half b + (j.val:ℝ)*r < x ∧ x ≤ half b+(j.val:ℝ)*r+r at h
      cases b
      · simp only [half,Bool.false_eq_true,if_false,zero_add] at h
        by_cases enough : 2*n ≤ j.val
        · let i : Fin (2*m) := ⟨j.val-2*n,by have := j.isLt; omega⟩
          have idx : (i.val:ℝ)+2*n=j.val := by exact_mod_cast (show i.val+2*n=j.val by dsimp [i]; omega)
          have even : i.val%2=0 := by dsimp [i]; omega
          apply Or.inl ∘ Or.inl
          apply keep (false,.inl i)
          rw [show A.start t (false,.inl i) = (i.val:ℝ)*r+t/2 by
            simpa [A,half] using regular_position hr hm false i even t]
          change _ ≤ x ∧ x ≤ _+r
          constructor <;> nlinarith only [h.1,h.2,move,congrArg (fun y : ℝ => y*r) idx]
        · apply Or.inl ∘ Or.inr
          have hj : (j.val:ℝ)+1 ≤ 2*n := by exact_mod_cast (show j.val+1 ≤ 2*n by omega)
          exact ⟨hx.1.le,by nlinarith only [h.2,move,mul_le_mul_of_nonneg_right hj hr.le]⟩
      · simp only [half,if_true] at h
        by_cases enough : j.val+2*n < 2*m
        · let i : Fin (2*m) := ⟨j.val+2*n,enough⟩
          have idx : (i.val:ℝ) = j.val+2*(n:ℝ) := by simp [i]
          have even : i.val%2=0 := by dsimp [i]; omega
          apply Or.inl ∘ Or.inl
          apply keep (true,.inl i)
          rw [show A.start t (true,.inl i) = 1/2+(i.val:ℝ)*r+(-t/2) by
            simpa [A,half] using regular_position hr hm true i even t]
          change _ ≤ x ∧ x ≤ _+r
          constructor <;> nlinarith only [h.1,h.2,move,congrArg (fun y : ℝ => y*r) idx]
        · right
          have hj : 2*(m:ℝ) ≤ j.val+2*(n:ℝ) := by exact_mod_cast (show 2*m ≤ j.val+2*n by omega)
          have hi : (j.val:ℝ)+1 ≤ 2*m := by exact_mod_cast j.isLt
          constructor <;> nlinarith only [h.1,h.2,move,mul_le_mul_of_nonneg_right hj hr.le,mul_le_mul_of_nonneg_right hi hr.le]
    · simp [moving] at red
  · have hs : A.start t (b,a) = A.x (b,a) := by
      simp [A,Pattern.start,projection,halfSwapPattern,partner,red]; ring
    exact Or.inl (Or.inl (keep (b,a) (hs.symm ▸ ⟨h.1.le,h.2⟩)))

private theorem exact_loss {u : ℝ} (hu : 16 ≤ u) (n : ℕ)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hphase : u*t = n) :
    1 - AngularBlock.len (shellPattern u hu) t ≤ t := by
  let r := 1/(4*u)
  let m := ⌊u⌋₊-1
  have up : 0 < u := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hm : 2*(m:ℝ)*r < 1/2 := by
    have hfl : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
    dsimp [m,r]; rw [Nat.cast_sub hfl,mul_one_div,div_lt_iff₀ (by positivity)]
    push_cast; linarith [Nat.floor_le up.le]
  have move : t/2 = 2*(n:ℝ)*r := by rw [← hphase]; dsimp [r]; field_simp; ring
  let S := (shellPattern u hu).sectionAt t
  let C := Icc (0:ℝ) (t/2)
  let D := Icc (1/2+2*m*r-t/2) (1/2+2*m*r)
  have inc : Ioc (0:ℝ) 1 ⊆ (S∪C)∪D := aligned_cover hr hm n ht move
  have compact : IsCompact ((S∪C)∪D) :=
    (((shellPattern u hu).isCompact_sectionAt ht).union isCompact_Icc).union isCompact_Icc
  have h := measureReal_mono (μ:=volume) inc compact.measure_lt_top.ne
  have s := measureReal_union_le (μ:=volume) S C
  have d := measureReal_union_le (μ:=volume) (S∪C) D
  have cvol : volume.real C = t/2 := by simp [C,Real.volume_real_Icc_of_le (by linarith [ht.1] : 0 ≤ t/2)]
  have dvol : volume.real D = t/2 := by
    dsimp [D]; rw [Real.volume_real_Icc_of_le (by linarith [ht.1])]; ring
  change 1-volume.real S ≤ t
  rw [cvol] at s; rw [dvol] at d
  rw [Real.volume_real_Ioc_of_le zero_le_one,sub_zero] at h
  linarith

/-- At height t the moving reds are at most t/2 from their original positions. -/
theorem insertion_loss_small {ι : Type*} [Fintype ι] (P : Pattern ι) (u : ℝ)
    (hu : 16 ≤ u) {t : ℝ} (ht : t ∈ Icc 0 (1/4)) :
    AngularBlock.len P t - AngularBlock.len ((shellPattern u hu).insert P) t ≤ 8*u*t := by
  let A := shellPattern u hu
  have ht1 : t ∈ Icc 0 1 := ⟨ht.1,by linarith [ht.2]⟩
  apply (CompactPlane.insertion_loss_le_outer A P ht1).trans
  have hz : A.sectionAt 0 = Icc 0 1 := by simpa [Pattern.sectionAt,projection] using CompactPlane.fst_carrier A
  have h := AngularBlock.length_shift A (show (0:ℝ) ∈ Icc 0 1 by norm_num) ht1
  simp only [AngularBlock.len,hz,Real.volume_real_Icc_of_le zero_le_one,sub_zero,zero_sub,abs_neg,abs_of_nonneg ht.1] at h
  nlinarith only [h,mul_le_mul_of_nonneg_right (shellPattern_card hu) ht.1]

/-- At distance ε from an integral phase, the Lipschitz bound costs at most 8ε. -/
theorem insertion_loss_aligned {ι : Type*} [Fintype ι] (P : Pattern ι) (u : ℝ)
    (hu : 16 ≤ u) {t ε : ℝ} (ht : t ∈ Icc 0 (1/4)) (he : ε ∈ Icc 0 (1/8))
    (z : ℤ) (phase : |u*t-z| ≤ ε) :
    AngularBlock.len P t - AngularBlock.len ((shellPattern u hu).insert P) t ≤ 9*(t+ε) := by
  have up : 0 < u := by linarith
  have ze : (0:ℤ) ≤ z := by
    by_contra! h
    have neg : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
    linarith [(abs_le.mp phase).2,he.2,mul_nonneg up.le ht.1]
  lift z to ℕ using ze
  let q := (z:ℝ)/u
  have delta : |q-t| ≤ ε/u := by
    dsimp [q]; rw [div_sub' up.ne',abs_div,abs_of_pos up]
    apply div_le_div_of_nonneg_right _ up.le
    simpa [abs_sub_comm,mul_comm] using phase
  have eqp : u*q=z := by dsimp [q]; field_simp
  have err := (abs_le.mp delta).2
  have inv : ε/u ≤ ε := div_le_self he.1 (by linarith)
  have hq : q ∈ Icc 0 1 := ⟨div_nonneg (Nat.cast_nonneg _) up.le,by linarith [ht.2,he.2]⟩
  have ht1 : t ∈ Icc 0 1 := ⟨ht.1,by linarith [ht.2]⟩
  apply (CompactPlane.insertion_loss_le_outer _ P ht1).trans
  have base := exact_loss hu z hq eqp
  have lip := AngularBlock.length_shift (shellPattern u hu) hq ht1
  have cap := mul_le_mul_of_nonneg_right (shellPattern_card hu) (abs_nonneg (q-t))
  have small := mul_le_mul_of_nonneg_left delta (by positivity : 0 ≤ 8*u)
  have cancel : 8*u*(ε/u) = 8*ε := by field_simp
  change 1-AngularBlock.len (shellPattern u hu) t ≤ _
  nlinarith only [base,lip,cap,small,cancel,err,inv,ht.1]

end
end PermutationStrips.HalfSwap
