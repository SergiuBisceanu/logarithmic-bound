import PermutationStrips.AngularBlockPath
import PermutationStrips.AngularLinearGame

/-! A quadratic drift first makes the mean section short. On the remaining
stages the same drift pays for an exponential moment of that section. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.AngularBlock
noncomputable section

private def halfway (c : ℕ) := (c-1)/2
private def tilt (i c : ℕ) (x : ℝ) := Real.exp (((min i c - halfway c : ℕ):ℝ)*x/128)
private def test (i c : ℕ) (x : ℝ) := x*tilt i c x - envelope i (halfway c)
private def damping (i c : ℕ) : ℝ := if i < halfway c then 1-2*envelope i (halfway c)/128 else 1

private theorem pay (z : ℝ) : (1-z)*Real.exp z ≤ 1 := by
  have h := Real.one_sub_le_exp_neg z
  rw [Real.exp_neg] at h
  simpa only [inv_mul_cancel₀ (Real.exp_pos _).ne'] using
    mul_le_mul_of_nonneg_right h (Real.exp_pos z).le

private theorem drift (i c : ℕ) {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) :
    test (i+1) c y ≤ damping i c * test i c x +
      tilt (i+1) c x * ((if i<c then x^2/128 else 0) - (x-y)) := by
  let m := halfway c
  have hm : m ≤ c := by dsimp [m,halfway]; omega
  have tmono : y*tilt (i+1) c y ≤ y*tilt (i+1) c x := by
    apply mul_le_mul_of_nonneg_left _ hy
    apply Real.exp_le_exp.mpr
    dsimp [tilt]; gcongr
  change y*tilt (i+1) c y - envelope (i+1) m ≤ _
  apply (sub_le_sub_right tmono _).trans
  by_cases he : i < m
  · have hi : i < c := by omega
    have noTilt (b : ℕ) (hb : b ≤ m) : tilt b c x = 1 := by
      simp [tilt, Nat.sub_eq_zero_of_le ((min_le_left b c).trans hb),m] at *
    have hb := envelope_step i m
    rw [if_pos he] at hb
    simp only [test,damping,show i<halfway c from he,if_true,if_pos hi,
      noTilt i he.le,noTilt (i+1) he,one_mul,mul_one]
    change y - envelope (i+1) m ≤ (1-2*envelope i m/128)*(x-envelope i m) + (x^2/128-(x-y))
    nlinarith only [hb,sq_nonneg (x-envelope i m)]
  · have hm' : m ≤ i := by omega
    have e : envelope (i+1) m = envelope i m := by simp [envelope,min_eq_right hm', min_eq_right (by omega : m ≤ i+1)]
    rw [e]
    simp only [test,damping,show ¬i<halfway c from he,if_false,one_mul]
    by_cases hi : i < c
    · have hclock : min (i+1) c - halfway c = (min i c - halfway c) + 1 := by change min (i+1) c - m = min i c - m + 1; omega
      have next : tilt (i+1) c x = tilt i c x * Real.exp (x/128) := by
        unfold tilt; rw [hclock, ← Real.exp_add]; congr 1; push_cast; ring
      have pos : 0 ≤ x*tilt i c x := mul_nonneg (hy.trans hyx) (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_left (pay (x/128)) pos
      rw [if_pos hi,next]
      change _ ≤ x*tilt i c x-envelope i m + tilt i c x*Real.exp (x/128)*(x^2/128-(x-y))
      nlinarith only [h]
    · have next : tilt (i+1) c x = tilt i c x := by
        simp [tilt,min_eq_right (by omega : c ≤ i+1),min_eq_right (by omega : c ≤ i)]
      rw [if_neg hi,next]; change _ ≤ x*tilt i c x - envelope i m + _; ring_nf; rfl

private theorem exists_drift_path {J : Type*} [Fintype J] (F : PathFamily) (chooseStep : F.HasStep J) (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i*radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : F.Path, F.depth p=n ∧ (Fintype.card (F.Index p) : ℝ) ≤ ∏ i ∈ Finset.range n, F.factor*U i ∧
      ∑ j, a j*test n (cut j) (len (F.pattern p) (t j)) ≤ 0 := by
  classical
  induction n generalizing a with
  | zero =>
    refine ⟨F.seed,F.seed_depth,by simp [F.seed_card],?_⟩
    apply Finset.sum_nonpos; intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (ha j)
    simpa [test,tilt,envelope] using sub_nonpos.mpr ((F.pattern F.seed).section_length_le_one (ht j))
  | succ n ih =>
    let b := fun j => damping n (cut j)
    have hb (j) : 0≤b j := by
      dsimp [b,damping]; split_ifs <;> linarith [(envelope_bounds n (halfway (cut j))).2]
    obtain ⟨p,hd,hcount,hprev⟩ := ih (fun j => a j*b j) (fun j => mul_nonneg (ha j) (hb j))
    let x := fun j => len (F.pattern p) (t j)
    let s := fun j => tilt (n+1) (cut j) (x j)
    have hs (j) : 0≤s j := (Real.exp_pos _).le
    obtain ⟨p',hd',hcount',hyx,hgain⟩ := chooseStep p t (fun j => a j*s j) ht
      (fun j => mul_nonneg (ha j) (hs j)) (fun j => n<cut j) (hU n) (hc n)
    let y := fun j => len (F.pattern p') (t j)
    refine ⟨p',hd'.trans (congrArg (· + 1) hd),?_,?_⟩
    · rw [Finset.prod_range_succ]
      exact hcount'.trans (mul_le_mul_of_nonneg_right hcount
        (mul_nonneg F.factor_nonneg (by linarith [hU n])))
    · let g := fun j => if n<cut j then (x j)^2/128 else 0
      change ∑ j, (a j*s j)*g j ≤ ∑ j, (a j*s j)*(x j-y j) at hgain
      change ∑ j, (a j*b j)*test n (cut j) (x j) ≤ 0 at hprev
      have step (j) : test (n+1) (cut j) (y j) ≤ b j*test n (cut j) (x j) + s j*(g j-(x j-y j)) :=
        drift n (cut j) measureReal_nonneg (hyx j)
      have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (step j) (ha j))
      change ∑ j, a j*test (n+1) (cut j) (y j) ≤ 0
      simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc] at hsum hgain hprev ⊢
      linarith only [hsum,hgain,hprev]

private def rate (c : ℕ) : ℝ := ((c - halfway c : ℕ):ℝ)/128

private theorem terminal (n c : ℕ) (hc : c ≤ n) {x : ℝ} (hx : x ∈ Icc 0 1) :
    moment (1+c) x - 2 ≤ rate c * test n c x := by
  rcases Nat.eq_zero_or_pos c with rfl|hp
  · simpa [rate,halfway] using sub_nonpos.mpr (moment_one_le_two hx.2)
  let m := halfway c
  have hm : m ≤ c := by dsimp [m,halfway]; omega
  have hclock : 1+c ≤ 2*(c-m) := by dsimp [m,halfway]; omega
  have hsize : c-m ≤ 128+m := by dsimp [m,halfway]; omega
  have he : rate c * envelope n m ≤ 1 := by
    have h : ((c-m:ℕ):ℝ) ≤ 128+(m:ℝ) := by exact_mod_cast hsize
    change (((c-m:ℕ):ℝ)/128) * (128/(128+(min n m:ℕ))) ≤ 1
    rw [min_eq_right (hm.trans hc)]; field_simp; linarith
  have hrate : ((1+c:ℕ):ℝ)/256 ≤ rate c := by
    have h : (1:ℝ)+c ≤ 2*((c-m:ℕ):ℝ) := by exact_mod_cast hclock
    change _ ≤ ((c-m:ℕ):ℝ)/128; push_cast; linarith
  have hmon : moment (1+c) x ≤ Real.exp (rate c*x) := by
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_right hrate hx.1]
  have t : tilt n c x = Real.exp (rate c*x) := by
    unfold tilt rate; rw [min_eq_right hc]; congr 1; ring
  have bound := pay (rate c*x)
  unfold test; rw [t]; change _ ≤ rate c * (x*Real.exp (rate c*x)-envelope n m)
  nlinarith only [he,hmon,bound]

/-- The first half of each active clock lowers its mean length. The remaining
steps pay for its exponential tilt, for arbitrary terminal weights. -/
theorem exists_moment_path_for {J : Type*} [Fintype J] (F : PathFamily) (chooseStep : F.HasStep J) (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i*radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : F.Path, F.depth p=n ∧ (Fintype.card (F.Index p) : ℝ) ≤ ∏ i ∈ Finset.range n, F.factor*U i ∧
      ∑ j, a j*(moment (1+min n (cut j)) (len (F.pattern p) (t j))-2) ≤ 0 := by
  classical
  let c := fun j => min n (cut j)
  have hrate (j) : 0 ≤ rate (c j) := by unfold rate; positivity
  obtain ⟨p,hd,hcount,hs⟩ := exists_drift_path F chooseStep t ht c U hU
    (fun i j h => hc i j (lt_of_lt_of_le h (min_le_right ..))) n (fun j => a j * rate (c j))
    (fun j => mul_nonneg (ha j) (hrate j))
  refine ⟨p,hd,hcount,le_trans (Finset.sum_le_sum (fun j _ => ?_)) hs⟩
  have bound := terminal n (c j) (min_le_left ..) ⟨measureReal_nonneg,(F.pattern p).section_length_le_one (ht j)⟩
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left bound (ha j)

/-- The moment estimate for the original two-colour shuffles. -/
theorem exists_moment_path {J : Type*} [Fintype J] (t : J → ℝ) (ht : ∀ j, t j ∈ Icc 0 1)
    (cut : J → ℕ) (U : ℕ → ℝ) (hU : ∀ i, 16 ≤ U i)
    (hc : ∀ i j, i < cut j → 8 ≤ U i*radius (t j)) (n : ℕ)
    (a : J → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ∃ p : Path, p.depth=n ∧ (Fintype.card p.Index : ℝ) ≤ ∏ i ∈ Finset.range n, 4*U i ∧
      ∑ j, a j*(moment (1+min n (cut j)) (len p.pattern (t j))-2) ≤ 0 :=
  exists_moment_path_for shuffleFamily (shuffle_hasStep J) t ht cut U hU hc n a ha

end
end PermutationStrips.AngularBlock
