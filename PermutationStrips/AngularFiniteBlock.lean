import PermutationStrips.AngularBlock
import PermutationStrips.AngularPacking
import PermutationStrips.CompactShuffle

/-! A single finite pattern controls every oblique projection at once. Its reflected
inner copy covers the opposite quadrant; its outer copy retains the diameter bound. -/

open Set MeasureTheory
open scoped BigOperators
namespace PermutationStrips.AngularBlock
open CompactPlane
noncomputable section

/-- Inserting every path twice in the half-shift, then inserting its mirror,
turns a simultaneous bound on the mean into a bound on all oblique projections. -/
private theorem block_from_paths {w : ℝ → ℝ}
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1) (k M : ℕ) (hM : 0<M)
    (p : Fin M → Path) (hcap : ∀ i, (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k))
    {A : ℝ} (hmean : ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/M) ≤ A) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ (2*M*Real.exp (8*k))^2 ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1/(2*(M:ℝ)^2) ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0<Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 2*A := by
  let P := fun i => (p i).pattern
  exact ⟨packedBlock hM P, packedBlock_bounds hw k M hM P
    (fun i => localGeometry_path (p i)) hcap hmean⟩

private theorem diameter_first_order {M : ℕ} (hm : 0<M) {d : ℝ}
    (hd : d≤1+1/(2*(M:ℝ)^2)) : d≤1+1/(M:ℝ) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  apply hd.trans (add_le_add_left (one_div_le_one_div_of_le (by positivity) ?_) _)
  nlinarith [sq_nonneg ((M:ℝ)-1)]

/-- Exactly 128k depth-k paths suffice for the simultaneous block. -/
theorem exists_linear_block {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 2≤k) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ (256*(k:ℝ)*Real.exp (8*k))^2 ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1/(32768*(k:ℝ)^2) ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0<Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 398/k := by
  have hk' : 0<k := by omega
  obtain ⟨p,hp,hw'⟩ := exists_linear_ensemble hm hw hmono hi hI k hk'
  obtain ⟨Q,hc,hd,hwidth,hlocal,hθ⟩ := block_from_paths hw k (128*k) (by positivity)
    p (fun i => (hp i).2) (A:=199/k) (by simpa using hw')
  refine ⟨Q,hc.trans_eq (by push_cast; ring),hd.trans_eq ?_,hwidth,hlocal,
    fun θ h => (hθ θ h).trans_eq (by ring)⟩
  push_cast; congr 2; ring

/-- The block built from exactly k squared paths. -/
theorem exists_quadratic_block {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 2≤k) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ (2*(k:ℝ)^2*Real.exp (8*k))^2 ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1/(k:ℝ)^2 ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0<Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 402/k := by
  have hk' : 0<k := by omega
  obtain ⟨p,hp,hw'⟩ := exists_quadratic_ensemble hm hw hmono hi hI k hk'
  obtain ⟨Q,hc,hd,hwidth,hlocal,hθ⟩ := block_from_paths hw k (k^2) (by positivity) p (fun i => (hp i).2)
    (A:=201/k) (by simpa using hw')
  refine ⟨Q,by simpa using hc,by simpa using diameter_first_order (by positivity) hd,hwidth,hlocal,fun θ h => (hθ θ h).trans_eq (by ring)⟩

/-- A larger quadratic sample recovers 260/k after reflection. -/
theorem exists_quadratic_block_260 {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 2≤k) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ (10240*(k:ℝ)^2*Real.exp (8*k))^2 ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1/(5120*(k:ℝ)^2) ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0<Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 260/k := by
  have hk' : 0<k := by omega
  obtain ⟨p,hp,hw'⟩ := exists_quadratic_ensemble_130 hm hw hmono hi hI k hk'
  obtain ⟨Q,hc,hd,hwidth,hlocal,hθ⟩ := block_from_paths hw k (5120*k^2) (by positivity) p (fun i => (hp i).2)
    (A:=130/k) (by simpa using hw')
  exact ⟨Q,hc.trans_eq (by push_cast; ring),by simpa using diameter_first_order (by positivity) hd,hwidth,hlocal,
    fun θ h => (hθ θ h).trans_eq (by ring)⟩

/-- The original cubic-sample formulation. -/
theorem exists_cubic_block {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 2≤k) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ (80*(k:ℝ)^3*Real.exp (8*k))^2 ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1/(40*(k:ℝ)^3) ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0 < Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 260/k := by
  have hk' : 0<k := by omega
  obtain ⟨p,hp,hw'⟩ := exists_cubic_ensemble hm hw hmono hi hI k hk'
  obtain ⟨Q,hc,hd,hwidth,hlocal,hθ⟩ := block_from_paths hw k (40*k^3) (by positivity) p hp
    (A:=130/k) (by simpa using hw')
  exact ⟨Q,hc.trans_eq (by push_cast; ring),by simpa using diameter_first_order (by positivity) hd,hwidth,hlocal,
    fun θ h => (hθ θ h).trans_eq (by ring)⟩

/-- The explicit budget for the reflected cubic construction is at most exp(32k). -/
theorem cubic_block_size_le_exp (k : ℕ) (hk : 0<k) :
    (80*(k:ℝ)^3*Real.exp (8*k))^2 ≤ Real.exp (32*k) := by
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have h2 : (2:ℝ)≤Real.exp k := by linarith [Real.add_one_le_exp (k:ℝ)]
  have hinner : 80*(k:ℝ)^3*Real.exp (8*k) ≤ Real.exp (16*k) := by
    calc
      _ = 2*(40*(k:ℝ)^3)*Real.exp (8*k) := by ring
      _ ≤ Real.exp k * Real.exp (7*k)*Real.exp (8*k) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul h2 (cubic_size_le_exp k hk) (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  calc
    _ ≤ (Real.exp (16*k))^2 := pow_le_pow_left₀ (by positivity) hinner 2
    _ = _ := by rw [sq,←Real.exp_add]; congr 1; ring

/-- Finite simultaneous block with an absolute square-count budget, near-unit
Euclidean diameter, and the regularity certificate for passage to a nested limit. -/
theorem exists_block {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 2≤k) :
    ∃ Q : FinitePattern, (Fintype.card Q.index : ℝ) ≤ Real.exp (1000*k) ∧
      Metric.diam (toEuclidean '' Q.pat.carrier) ≤ 1+1000/k ∧ (∀ i, Q.pat.w i ≤ 1/2) ∧
      LocalGeometry Q.pat ∧ ∀ θ, 0 < Angular.rho θ →
        w (Angular.rho θ)*Angular.length Q.pat.carrier θ ≤ 1000/k := by
  have hk' : 0<k := by omega
  have hkR : (2:ℝ)≤k := by exact_mod_cast hk
  have hkpos : (0:ℝ)<k := by positivity
  obtain ⟨Q,hcount,hdiam,hwidth,hlocal,hθ⟩ := exists_linear_block hm hw hmono hi hI k hk
  refine ⟨Q,hcount.trans ((linear_block_size_le_exp k hk).trans (Real.exp_le_exp.mpr (by linarith))),
    hdiam.trans (add_le_add_left ?_ _),hwidth,hlocal,fun θ h => (hθ θ h).trans ?_⟩
  · have hkle : (k:ℝ)≤32768*(k:ℝ)^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
    exact (one_div_le_one_div_of_le hkpos hkle).trans ((div_le_div_iff_of_pos_right hkpos).mpr (by norm_num))
  · exact (div_le_div_iff_of_pos_right hkpos).mpr (by norm_num)

end
end PermutationStrips.AngularBlock
