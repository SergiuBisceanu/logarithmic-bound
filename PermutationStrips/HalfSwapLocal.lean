import PermutationStrips.HalfSwapAngular
import PermutationStrips.CompactRegular

/-! In either half the squares of one colour form a row, with the same spacing
in both coordinates. A residual square can use the stationary row beside it. -/

open Set
namespace PermutationStrips.CompactPlane
open HalfSwap
noncomputable section

private def stripe {m : ℕ} (b : Bool) (c : Fin 2) : Fin m ↪ Child m where
  toFun j := (b, .inl ⟨2*j.val+c.val, by have := j.isLt; have := c.isLt; omega⟩)
  inj' := by
    intro j k eq
    have e := congrArg (fun z : Child m => ord z.2) eq
    change 2*j.val+c.val = 2*k.val+c.val at e
    exact Fin.ext (by omega)

private theorem stripe_coords {r : ℝ} {m : ℕ} {hr : 0<r} {hm : 2*m*r<1/2}
    (b : Bool) (c : Fin 2) (j : Fin m) :
    let P := halfSwapPattern r m hr hm
    P.x (stripe b c j) = half b+(2*(j.val:ℝ)+c.val)*r ∧
    P.y (stripe b c j) = half (if c.val=0 then !b else b)+(2*(j.val:ℝ)+c.val)*r := by
  have h : (2*j.val+c.val)%2 = c.val := by have := c.isLt; omega
  by_cases hc : c.val=0 <;> simp [halfSwapPattern,stripe,bottom,HalfSwap.start,ord,
    partner,moving,h,hc]

private theorem cell_distance {ι : Type*} (P : Pattern ι) {i j : ι} {p z : ℝ×ℝ}
    (hp : p ∈ cell P j) (hz : z ∈ cell P i) {w d : ℝ}
    (wj : P.w j ≤ w) (wi : P.w i ≤ w)
    (hx : |P.x j-P.x i| ≤ d) (hy : |P.y j-P.y i| ≤ d) : dist p z ≤ w+d := by
  rcases abs_le.mp hx with ⟨lx,ux⟩
  rcases abs_le.mp hy with ⟨ly,uy⟩
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (abs_le.mpr ⟨by linarith [hp.1.1,hz.1.2],by linarith [hp.1.2,hz.1.1]⟩)
    (abs_le.mpr ⟨by linarith [hp.2.1,hz.2.2],by linarith [hp.2.2,hz.2.1]⟩)

private def tailRow {m : ℕ} (b : Bool) : Fin m ↪ Child m where
  toFun j := if _hj : j.val=0 then (b,.inr ()) else stripe b 1 ⟨m-j.val,by have := j.isLt; omega⟩
  inj' := by
    intro j k e
    dsimp only at e
    split_ifs at e with hj hk hk
    · exact Fin.ext (hj.trans hk.symm)
    · exact False.elim (by have h := congrArg Prod.snd e; cases h)
    · exact False.elim (by have h := congrArg Prod.snd e; cases h)
    · have h := congrArg Fin.val ((stripe b 1).injective e)
      change m-j.val = m-k.val at h
      exact Fin.ext (by have := j.isLt; have := k.isLt; omega)

private theorem local_of_widths {r : ℝ} {m : ℕ} {hr : 0<r} {hm : 2*m*r<1/2}
    (mass : 1/8 ≤ m*r) (tailLo : r ≤ 1/2-2*m*r) (tailHi : 1/2-2*m*r ≤ 4*r) :
    LocalGeometry (halfSwapPattern r m hr hm) := by
  let P := halfSwapPattern r m hr hm
  let widthBound (i : Child m) : r ≤ P.w i ∧ P.w i ≤ 4*r := by
    rcases i with ⟨b,i|t⟩
    · exact ⟨le_rfl,by change r ≤ 4*r; linarith⟩
    · exact ⟨tailLo,tailHi⟩
  apply localGeometry_of_rows P hr mass
  rintro ⟨b,i|t⟩
  · let c : Fin 2 := ⟨i.val%2,by omega⟩
    let k : Fin m := ⟨i.val/2, by have := i.isLt; omega⟩
    have fk : stripe b c k = (b, .inl i) := by
      apply congrArg (fun q : Fin (2*m) => (b,Sum.inl q))
      apply Fin.ext
      change 2*(i.val/2)+i.val%2=i.val
      omega
    refine ⟨stripe b c,k,fk,fun j => (widthBound _).1,?_⟩
    intro j p hp z hz
    rw [← fk] at hz
    have bound (a : ℝ) :
        |(a+(2*(j.val:ℝ)+c.val)*r)-(a+(2*(k.val:ℝ)+c.val)*r)| ≤ 4*r*|(j.val:ℝ)-k.val| := by
      rw [show (a+(2*(j.val:ℝ)+c.val)*r)-(a+(2*(k.val:ℝ)+c.val)*r) =
        (2*r)*((j.val:ℝ)-k.val) by ring,abs_mul,abs_of_nonneg (by positivity : 0≤2*r)]
      nlinarith only [mul_nonneg hr.le (abs_nonneg ((j.val:ℝ)-k.val))]
    obtain ⟨xj,yj⟩ := stripe_coords (hr:=hr) (hm:=hm) b c j
    obtain ⟨xk,yk⟩ := stripe_coords (hr:=hr) (hm:=hm) b c k
    apply cell_distance P hp hz (widthBound _).2 (widthBound _).2
    · change |(halfSwapPattern r m hr hm).x _ - _| ≤ _
      rw [xj,xk]; exact bound _
    · change |(halfSwapPattern r m hr hm).y _ - _| ≤ _
      rw [yj,yk]; exact bound _
  · cases t
    have mpos : 0 < m := by
      by_contra! h
      have e : m=0 := by omega
      norm_num [e] at mass
    let k : Fin m := ⟨0,mpos⟩
    have fk : tailRow b k = (b, .inr ()) := by simp [tailRow,k]
    refine ⟨tailRow b,k,fk,fun j => (widthBound _).1,?_⟩
    intro j p hp z hz
    have xk : P.x (b, .inr ()) = half b+2*(m:ℝ)*r := by simp [P,halfSwapPattern,bottom,HalfSwap.start,ord]
    have yk : P.y (b, .inr ()) = half b+2*(m:ℝ)*r := by simp [P,halfSwapPattern,bottom,HalfSwap.start,ord,partner,moving]
    have diagonal : P.y (tailRow b j) = P.x (tailRow b j) := by
      by_cases hj : j.val=0
      · simp [tailRow,hj,xk,yk]
      · let n : Fin m := ⟨m-j.val,by have := j.isLt; omega⟩
        have he : tailRow b j = stripe b 1 n := by simp [tailRow,hj,n]
        rw [he]
        exact ((stripe_coords (hr:=hr) (hm:=hm) b 1 n).2).trans
          ((stripe_coords (hr:=hr) (hm:=hm) b 1 n).1).symm
    have gap : |P.x (tailRow b j) - P.x (b,.inr ())| ≤ 4*r*|(j.val:ℝ)-k.val| := by
      by_cases hj : j.val=0
      · have he : tailRow b j = (b,.inr ()) := by simp [tailRow,hj]
        rw [he,sub_self,abs_zero]; positivity
      · let n : Fin m := ⟨m-j.val,by have := j.isLt; omega⟩
        have he : tailRow b j = stripe b 1 n := by simp [tailRow,hj,n]
        have h := (stripe_coords (hr:=hr) (hm:=hm) b 1 n).1
        rw [he,xk]; change |(halfSwapPattern r m hr hm).x _ - _| ≤ _
        rw [h, show ((1 : Fin 2).val : ℝ) = 1 by norm_num, show (k.val:ℝ)=0 by simp [k]]
        change |(half b + (2*((m-j.val:ℕ):ℝ)+1)*r)-(half b+2*(m:ℝ)*r)| ≤ 4*r*|(j.val:ℝ)-0|
        rw [Nat.cast_sub j.isLt.le,sub_zero,abs_of_nonneg (Nat.cast_nonneg j.val : (0:ℝ) ≤ j.val)]
        have j1 : 1 ≤ (j.val:ℝ) := by exact_mod_cast (show 1 ≤ j.val by omega)
        exact abs_le.mpr ⟨by nlinarith [mul_nonneg hr.le (Nat.cast_nonneg j.val)],
          by nlinarith [mul_le_mul_of_nonneg_right j1 hr.le]⟩
    exact cell_distance P hp hz (widthBound _).2 (widthBound _).2 gap
      (by rw [diagonal,yk,← xk]; exact gap)

/-- At every scale the moving and fixed strips supply the same local mass
as an ordered row. The two positive remainders belong to stationary rows. -/
theorem localGeometry_halfSwap (u : ℝ) (hu : 16 ≤ u) : LocalGeometry (shellPattern u hu) := by
  let m := ⌊u⌋₊-1
  let r := 1/(4*u)
  have f : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
  have b : u-2 < (m:ℝ) ∧ (m:ℝ) ≤ u-1 := by
    dsimp only [m]; rw [Nat.cast_sub f,Nat.cast_one]
    exact ⟨by linarith [Nat.lt_floor_add_one u], by linarith [Nat.floor_le (by linarith : 0≤u)]⟩
  have hr : 0<r := by dsimp [r]; apply one_div_pos.mpr; linarith
  have ur : u*r=1/4 := by dsimp [r]; field_simp [show u ≠ 0 by linarith]
  have rsmall : r ≤ 1/16 := (div_le_iff₀ (by linarith : 0 < 4*u)).mpr (by linarith)
  have lo := mul_le_mul_of_nonneg_right b.1.le hr.le
  have hi := mul_le_mul_of_nonneg_right b.2 hr.le
  apply local_of_widths (r:=r) (m:=m) (hr:=hr) (hm:=by nlinarith only [ur,hi,hr])
  · nlinarith only [ur,lo,rsmall]
  · nlinarith only [ur,hi,hr]
  · nlinarith only [ur,lo]

end
end PermutationStrips.CompactPlane
