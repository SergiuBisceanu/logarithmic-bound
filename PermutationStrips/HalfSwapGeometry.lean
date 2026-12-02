import PermutationStrips.ShuffleStep

/-! The half-swap fixes each blue interval and exchanges paired red intervals
between two halves. Grouping a moving red copy with a fixed blue copy gives a
lower bound on the loss of section length for an arbitrary compact section. -/

open Set MeasureTheory
open scoped BigOperators

namespace PermutationStrips.HalfSwap
noncomputable section

def copy (a w : ℝ) (F : Set ℝ) : Set ℝ := (fun x => a+w*x) '' F

theorem compact_copy {F : Set ℝ} (hF : IsCompact F) (a w : ℝ) :
    IsCompact (copy a w F) := hF.image (by fun_prop)

theorem length_copy (F : Set ℝ) (a : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    volume.real (copy a w F) = w * volume.real F := by
  rcases hw.eq_or_lt with h|h
  · rw [← h]
    simp only [zero_mul]
    have hm : volume (copy a 0 F) ≤ volume ({a} : Set ℝ) := by
      apply measure_mono; rintro _ ⟨z,_,rfl⟩; simp
    rw [measureReal_def, show volume (copy a 0 F) = 0 by simpa using hm]
    rfl
  · exact Shuffle.measure_affine _ _ h _

theorem pair_length {F : Set ℝ} (hF : IsCompact F) (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    volume.real (copy a r F ∪ copy b r F) + r * (Shuffle.overlap F ((a-b)/r)).toReal
      = 2*r*volume.real F := by
  have he : copy a r F ∩ copy b r F = copy a r {x | x ∈ F ∧ x+(a-b)/r ∈ F} := by
    ext z; constructor
    · rintro ⟨⟨x,hx,rfl⟩,⟨y,hy,hyx⟩⟩
      have hy' : x+(a-b)/r = y := by
        field_simp
        linarith
      exact ⟨x, ⟨hx, hy' ▸ hy⟩, rfl⟩
    · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨⟨x,hx,rfl⟩, ⟨_,hx',by field_simp; ring⟩⟩
  have h := measureReal_union_add_inter (μ:=volume) (compact_copy hF b r).measurableSet
    (compact_copy hF a r).measure_lt_top.ne (compact_copy hF b r).measure_lt_top.ne
  rw [he, length_copy _ _ hr.le, length_copy _ _ hr.le, length_copy _ _ hr.le] at h
  change _ + r * volume.real {x : ℝ | x ∈ F ∧ x+(a-b)/r ∈ F} = _
  linarith

/-- Four regular strips in slot i. The two red strips have opposite slopes,
so their shifts can be ordered by distance from the nearer endpoint. -/
def slot (F : Set ℝ) (r t : ℝ) (i : ℕ) : Set ℝ :=
  let a := 2*i*r
  let τ := min t (1-t)
  (copy (a+τ/2) r F ∪ copy (a+r) r F) ∪
    (copy (a+(1-τ)/2) r F ∪ copy (a+1/2+r) r F)

/-- The regular strips together with the two fixed residual pieces. A zero
residual contributes at most two points and hence no length. -/
def sectionSlice (r : ℝ) (m : ℕ) (t : ℝ) (F : Set ℝ) : Set ℝ :=
  let a := 2*m*r
  let w := 1/2-a
  (⋃ i : Fin m, slot F r t i) ∪ (copy a w F ∪ copy (1/2+a) w F)

private theorem slot_gain {F : Set ℝ} (hF : IsCompact F) {r : ℝ} (hr : 0<r) (t : ℝ) (i : ℕ) :
    volume.real (slot F r t i) + r*(Shuffle.overlap F (min t (1-t)/(2*r)-1)).toReal
      ≤ 4*r*volume.real F := by
  let a : ℝ := 2*i*r
  let τ := min t (1-t)
  let A := copy (a+τ/2) r F ∪ copy (a+r) r F
  let B := copy (a+(1-τ)/2) r F
  let C := copy (a+1/2+r) r F
  have hs : ((a+τ/2)-(a+r))/r = τ/(2*r)-1 := by field_simp; ring
  have hA := pair_length hF (a+τ/2) (a+r) hr
  rw [hs] at hA
  have hB := length_copy F (a+(1-τ)/2) hr.le
  have hC := length_copy F (a+1/2+r) hr.le
  have hBC := measureReal_union_le (μ:=volume) B C
  have hABC := measureReal_union_le (μ:=volume) A (B ∪ C)
  change volume.real (A ∪ (B ∪ C)) + r*(Shuffle.overlap F (τ/(2*r)-1)).toReal ≤ _
  change volume.real A + _ = _ at hA
  change volume.real B = _ at hB
  change volume.real C = _ at hC
  linarith

theorem section_gain {F : Set ℝ} (hF : IsCompact F) {r : ℝ} (hr : 0<r)
    (m : ℕ) (hm : 2*(m:ℝ)*r ≤ 1/2) (t : ℝ) :
    (m:ℝ)*r*(Shuffle.overlap F (min t (1-t)/(2*r)-1)).toReal ≤
      volume.real F - volume.real (sectionSlice r m t F) := by
  let a : ℝ := 2*m*r
  let w : ℝ := 1/2-a
  let X := ⋃ i : Fin m, slot F r t i
  let L := copy a w F
  let R := copy (1/2+a) w F
  let H := (Shuffle.overlap F (min t (1-t)/(2*r)-1)).toReal
  have hw : 0 ≤ w := sub_nonneg.mpr hm
  have hX : volume.real X ≤ (m : ℝ)*(4*r*volume.real F-r*H) := by
    calc
      _ ≤ ∑ i : Fin m, volume.real (slot F r t i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : Fin m, (4*r*volume.real F-r*H) := Finset.sum_le_sum fun i _ =>
        by linarith only [slot_gain hF hr t i]
      _ = _ := by simp; ring
  have hL : volume.real L = w*volume.real F := length_copy _ _ hw
  have hR : volume.real R = w*volume.real F := length_copy _ _ hw
  have hLR := measureReal_union_le (μ:=volume) L R
  have hall := measureReal_union_le (μ:=volume) X (L ∪ R)
  change (m:ℝ)*r*H ≤ volume.real F-volume.real (X ∪ (L ∪ R))
  dsimp only [w,a] at hL hR
  nlinarith only [hL,hR,hLR,hall,hX]

abbrev Axis (m : ℕ) := Fin (2*m) ⊕ Unit
abbrev Child (m : ℕ) := Bool × Axis m

def ord {m : ℕ} : Axis m → ℕ
  | .inl i => i.val
  | .inr _ => 2*m

def width (r : ℝ) {m : ℕ} : Axis m → ℝ
  | .inl _ => r
  | .inr _ => 1/2-2*m*r

def start (r : ℝ) {m : ℕ} (a : Axis m) := (ord a:ℝ)*r
def half (b : Bool) : ℝ := if b then 1/2 else 0
def moving {m : ℕ} : Axis m → Bool
  | .inl i => decide (i.val % 2 = 0)
  | .inr _ => false

private theorem ord_le {m : ℕ} (a : Axis m) : ord a ≤ 2*m := by
  cases a with
  | inl i => exact i.isLt.le
  | inr _ => exact le_rfl

private theorem ord_injective (m : ℕ) : Function.Injective (ord (m:=m)) := by
  rintro (i|u) (j|v) hij
  · exact congrArg Sum.inl (Fin.ext hij)
  · exact False.elim (i.isLt.ne hij)
  · exact False.elim (j.isLt.ne hij.symm)
  · simp

private theorem cross_index (g : ℕ → ℝ) (n : ℕ) {x : ℝ} (h0 : g 0 < x)
    (hn : x ≤ g n) : ∃ i < n, g i < x ∧ x ≤ g (i+1) := by
  induction n with
  | zero => linarith
  | succ n ih =>
    by_cases h : x ≤ g n
    · obtain ⟨i,hi,hx⟩ := ih h
      exact ⟨i,by omega,hx⟩
    · exact ⟨n,by omega,lt_of_not_ge h,hn⟩

private theorem local_bounds {m : ℕ} {r : ℝ} (hr : 0<r) (hm : 2*m*r<1/2) (a : Axis m) :
    0 ≤ start r a ∧ start r a+width r a ≤ 1/2 := by
  cases a with
  | inl i =>
    have hi : (i.val:ℝ)+1 ≤ 2*m := by exact_mod_cast i.isLt
    constructor
    · change 0 ≤ (i.val:ℝ)*r; positivity
    · change (i.val:ℝ)*r+r≤1/2
      nlinarith only [hm,mul_le_mul_of_nonneg_right hi hr.le]
  | inr u =>
    dsimp [start,ord,width]
    constructor <;> first | positivity | push_cast; linarith

private theorem local_cover {m : ℕ} {r : ℝ} (_hr : 0<r)
    {x : ℝ} (hx : x ∈ Ioc (0:ℝ) (1/2)) :
    ∃ a : Axis m, x ∈ Ioc (start r a) (start r a+width r a) := by
  by_cases h : x ≤ 2*m*r
  · obtain ⟨i,hi,hl,hh⟩ := cross_index (fun j => (j:ℝ)*r) (2*m)
      (x:=x) (by simpa using hx.1) (by simpa using h)
    exact ⟨.inl ⟨i,hi⟩,hl,by simpa [start,ord,width,add_mul] using hh⟩
  · refine ⟨.inr (), ?_⟩
    simp only [mem_Ioc,start,ord,width,Nat.cast_mul,Nat.cast_ofNat]
    constructor <;> linarith [hx.2]

private theorem local_separate {m : ℕ} {r : ℝ} (hr : 0<r) {a b : Axis m}
    (h : ord a < ord b) : start r a+width r a ≤ start r b := by
  cases a with
  | inl i =>
    have hi : (i.val:ℝ)+1 ≤ (ord b:ℝ) := by exact_mod_cast h
    change (i.val:ℝ)*r+r ≤ (ord b:ℝ)*r
    nlinarith only [mul_le_mul_of_nonneg_right hi hr.le]
  | inr _ => exact False.elim (not_lt_of_ge (ord_le b) h)

def bottom (r : ℝ) {m : ℕ} (z : Child m) : ℝ := half z.1 + start r z.2
def partner {m : ℕ} (z : Child m) : Child m :=
  (if moving z.2 then !z.1 else z.1,z.2)

private theorem partner_involutive (m : ℕ) : Function.Involutive (partner (m:=m)) := by
  rintro ⟨b,a⟩
  by_cases h : moving a = true <;> simp [partner,h]

private theorem axis_cover {m : ℕ} {r : ℝ} (hr : 0<r) (hm : 2*m*r<1/2) :
    (⋃ z : Child m, Ioc (bottom r z) (bottom r z+width r z.2)) = Ioc 0 1 := by
  ext x; constructor
  · intro hx; obtain ⟨⟨b,a⟩,hx⟩ := mem_iUnion.mp hx
    have H := local_bounds hr hm a
    cases b <;> simp only [mem_Ioc,bottom,half,Bool.false_eq_true,if_false,if_true] at hx <;>
      exact ⟨by linarith [hx.1,H.1],by linarith [hx.2,H.2]⟩
  · intro hx
    by_cases h : x ≤ 1/2
    · obtain ⟨a,ha⟩ := local_cover (m:=m) hr (show x ∈ Ioc (0:ℝ) (1/2) from ⟨hx.1,h⟩)
      exact mem_iUnion.mpr ⟨(false,a),by simpa [bottom,half] using ha⟩
    · obtain ⟨a,ha⟩ := local_cover (m:=m) hr (show x-1/2 ∈ Ioc (0:ℝ) (1/2) from
        ⟨by linarith, by linarith [hx.2]⟩)
      exact mem_iUnion.mpr ⟨(true,a),by
        change 1/2+start r a < x ∧ x ≤ 1/2+start r a+width r a
        exact ⟨by linarith [ha.1],by linarith [ha.2]⟩⟩

private theorem axis_disjoint {m : ℕ} {r : ℝ} (hr : 0<r) (hm : 2*m*r<1/2) :
    Pairwise fun i j : Child m => Disjoint (Ioc (bottom r i) (bottom r i+width r i.2))
      (Ioc (bottom r j) (bottom r j+width r j.2)) := by
  rintro ⟨b,a⟩ ⟨c,d⟩ h
  have ha := local_bounds hr hm a
  have hd := local_bounds hr hm d
  by_cases he : b=c
  · subst c
    have hne : ord a ≠ ord d := fun hn => h (congrArg (fun z => (b,z)) (ord_injective m hn))
    rcases lt_or_gt_of_ne hne with hh|hh
    · apply Ioc_disjoint_Ioc_of_le
      dsimp [bottom]; linarith only [local_separate hr hh]
    · apply Disjoint.symm; apply Ioc_disjoint_Ioc_of_le
      dsimp [bottom]; linarith only [local_separate hr hh]
  · cases b <;> cases c <;> simp_all only [ne_eq,not_true_eq_false, Bool.false_eq_true,
      Bool.true_eq_false,not_false_eq_true]
    · apply Ioc_disjoint_Ioc_of_le
      dsimp [bottom,half]; linarith only [ha.2,hd.1]
    · apply Disjoint.symm; apply Ioc_disjoint_Ioc_of_le
      dsimp [bottom,half]; linarith only [hd.2,ha.1]

/-- Exchange the red intervals between the halves, fixing blue intervals
and the two positive tails. -/
def halfSwapPattern (r : ℝ) (m : ℕ) (hr : 0<r) (hm : 2*m*r<1/2) : Pattern (Child m) where
  x := bottom r
  y := fun z => bottom r (partner z)
  w := fun z => width r z.2
  wpos z := by rcases z with ⟨b,i|u⟩; exact hr; exact sub_pos.mpr hm
  x_cover := axis_cover hr hm
  x_disjoint := axis_disjoint hr hm
  y_cover := by
    rw [← axis_cover hr hm]
    ext x; simp only [mem_iUnion]
    constructor
    · rintro ⟨z,hx⟩; exact ⟨partner z,hx⟩
    · rintro ⟨z,hx⟩; exact ⟨partner z, by
        rw [partner_involutive m z]; exact hx⟩
  y_disjoint := fun _ _ h => axis_disjoint hr hm (fun he => h ((partner_involutive m).injective he))

@[simp] theorem card_children (m : ℕ) : Fintype.card (Child m) = 4*m+2 := by
  simp [Child,Axis,Fintype.card_prod,Fintype.card_sum]; omega

private def regularStart (r t : ℝ) (b blue : Bool) (i : ℕ) :=
  2*i*r + if blue then (if b then 1/2+r else r) else (if b then (1-t)/2 else t/2)

private theorem regular_in_slot (r t : ℝ) (b blue : Bool) (i : ℕ) (F : Set ℝ) :
    copy (regularStart r t b blue i) r F ⊆ slot F r t i := by
  cases b <;> cases blue <;> by_cases h : t ≤ 1-t
  all_goals
    simp only [regularStart,Bool.false_eq_true,if_false,if_true]
    intro x hx
    simp only [slot,Set.mem_union]
    first | rw [min_eq_left h] | rw [min_eq_right (le_of_not_ge h)]
    try simp only [sub_sub_cancel]
    first | exact Or.inl (Or.inl hx) | exact Or.inl (Or.inr hx) |
        exact Or.inr (Or.inl hx) | exact Or.inr (Or.inr (by simpa only [add_assoc] using hx))

private theorem regular_coord (r : ℝ) (m : ℕ) (hr : 0<r) (hm : 2*m*r<1/2)
    (t : ℝ) (b : Bool) (j : Fin (2*m)) :
    (halfSwapPattern r m hr hm).start t (b,Sum.inl j) =
      regularStart r t b (decide (j.val%2=1)) (j.val/2) := by
  by_cases hj : j.val%2=0
  · have hc : (j.val:ℝ)=2*((j.val/2:ℕ):ℝ) := by exact_mod_cast (show j.val=2*(j.val/2) by omega)
    cases b <;> simp [Pattern.start,halfSwapPattern,projection,bottom,half,start,ord,partner,
      moving,hj,regularStart,hc] <;> ring
  · have hj' : j.val%2=1 := by omega
    have hc : (j.val:ℝ)=2*((j.val/2:ℕ):ℝ)+1 := by
      exact_mod_cast (show j.val=2*(j.val/2)+1 by omega)
    cases b <;> simp [Pattern.start,halfSwapPattern,projection,bottom,half,start,ord,partner,
      moving,hj',regularStart,hc] <;> ring

/-- Each child section is one of the four regular copies in its slot, or
one of the two stationary tail copies. -/
theorem insertion_subset {ι : Type*} (P : Pattern ι) (r : ℝ) (m : ℕ) (hr : 0<r)
    (hm : 2*m*r<1/2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ((halfSwapPattern r m hr hm).insert P).sectionAt t ⊆ sectionSlice r m t (P.sectionAt t) := by
  rw [Pattern.sectionAt_insert _ _ ht]
  apply iUnion_subset
  rintro ⟨b,j|u⟩
  · let i : Fin m := ⟨j.val/2,by have := j.isLt; omega⟩
    rw [regular_coord]
    change copy (regularStart r t b _ i.val) r (P.sectionAt t) ⊆ _
    exact (regular_in_slot _ _ _ _ _ _).trans
      ((subset_iUnion (fun i : Fin m => slot (P.sectionAt t) r t i) i).trans subset_union_left)
  · have htail : (halfSwapPattern r m hr hm).start t (b,Sum.inr u) = half b+2*m*r := by
      simp [Pattern.start,halfSwapPattern,projection,bottom,half,start,ord,partner,moving]
      ring
    rw [htail]
    change copy (half b+2*m*r) (1/2-2*m*r) (P.sectionAt t) ⊆ _
    cases b
    · change copy (0+2*(m:ℝ)*r) (1/2-2*m*r) (P.sectionAt t) ⊆ _
      rw [zero_add]
      exact subset_union_of_subset_right subset_union_left _
    · exact subset_union_of_subset_right subset_union_right _

private theorem slot_compact {F : Set ℝ} (hF : IsCompact F) (r t : ℝ) (i : ℕ) :
    IsCompact (slot F r t i) :=
  ((compact_copy hF _ _).union (compact_copy hF _ _)).union
    ((compact_copy hF _ _).union (compact_copy hF _ _))

theorem section_compact {F : Set ℝ} (hF : IsCompact F) (r : ℝ) (m : ℕ) (t : ℝ) :
    IsCompact (sectionSlice r m t F) :=
  (isCompact_iUnion (ι:=Fin m) fun i => slot_compact hF r t i).union
    ((compact_copy hF _ _).union (compact_copy hF _ _))

/-- The selected red/blue pairs give this length saving for an actual
insertion into a finite matching. -/
theorem insertion_saving {ι : Type*} [Finite ι] (P : Pattern ι)
    (r : ℝ) (m : ℕ) (hr : 0<r) (hm : 2*m*r<1/2) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (m:ℝ)*r*(Shuffle.overlap (P.sectionAt t) (min t (1-t)/(2*r)-1)).toReal ≤
      volume.real (P.sectionAt t)-volume.real (((halfSwapPattern r m hr hm).insert P).sectionAt t) := by
  have hc := P.isCompact_sectionAt ht
  have h := section_gain hc hr m hm.le t
  exact h.trans (sub_le_sub_left (measureReal_mono (insertion_subset P r m hr hm ht)
    (section_compact hc r m t).measure_lt_top.ne) _)

end
end PermutationStrips.HalfSwap
