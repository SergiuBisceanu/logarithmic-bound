import PermutationStrips.AngularBlockMesh
import PermutationStrips.Schedule
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The finite simultaneous weighted block. The choice of the shell at every stage
uses the same deterministic scale schedule, for arbitrary monotone measurable weights. -/

open Set MeasureTheory
open scoped BigOperators

namespace PermutationStrips.AngularBlock
noncomputable section

private theorem envelope_weight {k : ℕ} (hk : 0<k) {z : ℝ} (hz : z ∈ Icc 0 1) :
    z*envelope k ⌊(k:ℝ)*z⌋₊ ≤ 128/(k:ℝ) := by
  have hn : 0≤ (k:ℝ)*z := mul_nonneg (Nat.cast_nonneg _) hz.1
  have hle : ⌊(k:ℝ)*z⌋₊ ≤ k := by
    exact_mod_cast (Nat.floor_le hn).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hz.2)
  have hfloor := Nat.lt_floor_add_one ((k:ℝ)*z)
  unfold envelope
  rw [min_eq_right hle]
  have hp : (0:ℝ)<k := by exact_mod_cast hk
  apply (le_div_iff₀ hp).mpr
  rw [mul_right_comm,mul_div_assoc',div_le_iff₀ (by positivity)]
  nlinarith

theorem radius_mem_of_interior {t : ℝ} (ht : t ∈ Ioo 0 1) : radius t ∈ Ioc 0 (1/2) := by
  refine ⟨lt_min ht.1 (sub_pos.mpr ht.2),?_⟩
  unfold radius
  rcases le_total t (1-t) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; linarith

theorem scheduled_scale_ge {k i : ℕ} (w : ℝ → ℝ) : 16≤16*Real.exp (Schedule.cost k i w) := by
  have hpos : 0≤Schedule.cost k i w := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro x hx; unfold Schedule.density; split_ifs <;> simp [hx.1.le]
  linarith [Real.one_le_exp hpos]

theorem scheduled_scale_active {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2))) {k i : ℕ} {r : ℝ}
    (hr : r ∈ Ioc 0 (1/2)) (ha : i < ⌊(k:ℝ)*w r⌋₊) : 8≤(16*Real.exp (Schedule.cost k i w))*r := by
  apply Schedule.active_scale hm (fun x hx => (hw x hx).1) hmono hi hr
  rw [Schedule.active_eq (hw _ hr)]
  exact Finset.mem_range.mpr ha

/-- The complete schedule uses at most exp(8k) squares per path. -/
private theorem schedule_budget_eight {k : ℕ} {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3) :
    (∏ i ∈ Finset.range k, 8*(16*Real.exp (Schedule.cost k i w))) ≤ Real.exp (8*k) := by
  have he (i) : (8:ℝ)*(16*Real.exp (Schedule.cost k i w)) =
      Real.exp (Real.log 128 + Schedule.cost k i w) := by
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<128)]; ring
  simp_rw [he]
  rw [← Real.exp_sum,Real.exp_le_exp,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hcost := Schedule.total_cost (k:=k) hm hw hi
  have hlog : Real.log 128 ≤ 5 := by
    rw [show (128:ℝ)=(2:ℝ)^7 by norm_num,Real.log_pow]
    norm_num; linarith [Real.log_two_lt_d9]
  nlinarith [mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

/-- Both strip families fit the same square budget. -/
theorem schedule_budget_for (F : PathFamily) (hfactor : F.factor ≤ 8) {k : ℕ} {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3) :
    (∏ i ∈ Finset.range k, F.factor*(16*Real.exp (Schedule.cost k i w))) ≤ Real.exp (8*k) := by
  apply le_trans _ (schedule_budget_eight hm hw hi hI)
  apply Finset.prod_le_prod
  · intro i _; exact mul_nonneg F.factor_nonneg (by positivity)
  · intro i _; exact mul_le_mul_of_nonneg_right hfactor (by positivity)

theorem schedule_budget {k : ℕ} {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3) :
    (∏ i ∈ Finset.range k, 4*(16*Real.exp (Schedule.cost k i w))) ≤ Real.exp (8*k) :=
  schedule_budget_for shuffleFamily (by norm_num [shuffleFamily]) hm hw hi hI

/-- Use one mesh in both halves of the height interval. Nondecreasing weights
permit rounding toward height one half, including at every jump. -/
private theorem ensemble_from_mesh (F : PathFamily) (hfactor : F.factor ≤ 8) {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k M : ℕ) (hk : 0<k) (hM : 0<M) (A : ℝ)
    (solve : ∀ (J : Type) [Fintype J] [Nonempty J] (t z : J → ℝ) (U : ℕ → ℝ),
      (∀ j, t j ∈ Icc 0 1) → (∀ j, z j ∈ Icc 0 1) → (∀ i, 16≤U i) →
      (∀ i j, i < ⌊(k:ℝ)*z j⌋₊ → 8≤U i*radius (t j)) → Real.log (Fintype.card J) ≤ 10*k →
      ∃ p : Fin M → F.Path, (∀ i, F.depth (p i)=k ∧
        (Fintype.card (F.Index (p i)) : ℝ) ≤ ∏ i ∈ Finset.range k, F.factor*U i) ∧
        ∀ j, z j*((∑ i, len (F.pattern (p i)) (t j))/M) ≤ A) :
    ∃ p : Fin M → F.Path, (∀ i, F.depth (p i)=k ∧ (Fintype.card (F.Index (p i)) : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (F.pattern (p i)) t)/(M:ℝ)) ≤ A+1/k := by
  classical
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  let B := Real.exp (8*k)
  have hB : 1≤B := Real.one_le_exp (by positivity)
  let n := ⌈(k:ℝ)*B⌉₊
  have hn : 0<n := Nat.ceil_pos.mpr (mul_pos hkp (by linarith))
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let J := Bool × Fin n
  let t := meshHeight n
  let r := fun j : J => radius (t j)
  have hr (j : J) : r j ∈ Ioc 0 (1/2) := by
    change radius (meshHeight n j) ∈ _
    rw [radius_meshHeight hn]
    exact meshRad_mem hn _
  let U := fun i => 16*Real.exp (Schedule.cost k i w)
  have hMp : (0:ℝ)<M := by exact_mod_cast hM
  have hkn : (k:ℝ)*B ≤ n := Nat.le_ceil _
  have hnup : (n:ℝ) ≤ (k:ℝ)*B+1 := (Nat.ceil_lt_add_one (mul_nonneg hkp.le (by linarith : 0≤B))).le
  have hk1 : 1≤(k:ℝ) := by exact_mod_cast hk
  have h1 : 1≤(k:ℝ)*B := by simpa using mul_le_mul hk1 hB zero_le_one hkp.le
  have hlog : Real.log (Fintype.card J) ≤ 10*k := by
    apply (Real.log_le_iff_le_exp (by exact_mod_cast Fintype.card_pos (α:=J))).mpr
    have hfour : 4*(k:ℝ) ≤ Real.exp (2*k) := by
      calc
        _ ≤ (1+(k:ℝ))^2 := by nlinarith [sq_nonneg ((k:ℝ)-1)]
        _ ≤ (Real.exp k)^2 := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k:ℝ)]) 2
        _ = _ := by rw [sq,←Real.exp_add]; congr 1; ring
    calc
      (Fintype.card J:ℝ) = 2*(n:ℝ) := by simp [J]
      _ ≤ 4*(k:ℝ)*B := by linarith
      _ ≤ Real.exp (2*k)*B := mul_le_mul_of_nonneg_right hfour (by linarith)
      _ = _ := by dsimp [B]; rw [←Real.exp_add]; congr 1; ring
  obtain ⟨p,hcard,hmean⟩ := solve J t (fun j => w (r j)) U (meshHeight_mem hn)
    (fun j => hw _ (hr j)) (fun _ => scheduled_scale_ge w)
    (fun _ j => scheduled_scale_active hm hw hmono hi (hr j)) hlog
  have hp (i) : (Fintype.card (F.Index (p i)) : ℝ) ≤ B := (hcard i).2.trans (schedule_budget_for F hfactor hm hw hi hI)
  refine ⟨p,fun i => ⟨(hcard i).1,hp i⟩,?_⟩
  intro x hx
  obtain ⟨j,hjr,hjt⟩ := mesh_round hn hx
  have hx01 : x ∈ Icc 0 1 := ⟨hx.1.le,hx.2.le⟩
  have hjs := meshHeight_mem hn j
  have hweight := hmono (radius_mem_of_interior hx) (hr j) hjr
  have hwj := hw _ (hr j)
  have hB1 : B/n ≤ 1/(k:ℝ) := (div_le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n) hkp).mpr
    (by linarith)
  have hf (i) : len (F.pattern (p i)) x ≤ len (F.pattern (p i)) (t j) + 1/(k:ℝ) := by
    have h := length_shift (F.pattern (p i)) hx01 hjs
    apply h.trans (add_le_add_left _ _)
    calc
      _ ≤ 2*B*(1/(2*(n:ℝ))) := by gcongr; exact hp i
      _ = B/n := by ring
      _ ≤ _ := hB1
  have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hf i)
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  let H := fun s => (∑ i, len (F.pattern (p i)) s)/(M:ℝ)
  have hshift : H x ≤ H (t j)+1/k := by
    dsimp only [H]; rw [div_le_iff₀ hMp]
    exact hsum.trans_eq (by field_simp)
  have hnon : 0≤H x := div_nonneg (Finset.sum_nonneg fun _ _ => measureReal_nonneg) hMp.le
  calc
    _ ≤ w (r j)*H x := mul_le_mul_of_nonneg_right hweight hnon
    _ ≤ w (r j)*(H (t j)+1/k) := mul_le_mul_of_nonneg_left hshift hwj.1
    _ ≤ A+1/k := by
      rw [mul_add]
      exact add_le_add (hmean j) (mul_le_of_le_one_left (by positivity) hwj.2)

/-- Weighted paths at all heights for an arbitrary sample size and exponential rate. -/
theorem exists_weighted_ensemble_for (F : PathFamily) (hfactor : F.factor ≤ 8)
    (chooseStep : ∀ (J : Type) [Fintype J], F.HasStep J) {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k M : ℕ) (hk : 0<k) (hM : 0<M) {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∃ p : Fin M → F.Path, (∀ i, F.depth (p i)=k ∧ (Fintype.card (F.Index (p i)) : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (F.pattern (p i)) t)/(M:ℝ)) ≤
        (1+128*(1+η))/k + 10*k/(η*M) := by
  let A := (1+η)*(128/k)+(10*k)/(η*M)
  obtain ⟨p,hp,h⟩ := ensemble_from_mesh F hfactor hm hw hmono hi hI k M hk hM A (by
    intro J _ _ t z U ht hz hU hc hlog
    obtain ⟨p,hp,hh⟩ := weighted_paths_on_mesh_for F (chooseStep J) k M hM t z ht hz (fun j => ⌊(k:ℝ)*z j⌋₊) U hU hc
      (μ:=128/k) (by positivity) (fun j => envelope_weight hk (hz j)) hη hη1
    exact ⟨p,hp,fun j => (hh j).trans (add_le_add_left (div_le_div_of_nonneg_right hlog (by positivity)) _)⟩)
  exact ⟨p,hp,fun t ht => (h t ht).trans_eq (by dsimp [A]; ring)⟩

/-- The corresponding ensemble for the original two-colour shuffles. -/
theorem exists_weighted_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k M : ℕ) (hk : 0<k) (hM : 0<M) {η : ℝ} (hη : 0<η) (hη1 : η≤1) :
    ∃ p : Fin M → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(M:ℝ)) ≤
        (1+128*(1+η))/k + 10*k/(η*M) :=
  exists_weighted_ensemble_for shuffleFamily (by norm_num [shuffleFamily]) shuffle_hasStep
    hm hw hmono hi hI k M hk hM hη hη1

/-- Accumulating exponential moments along each path gives a simultaneous estimate
for any sample size with error proportional to 1/M. -/
theorem exists_moment_ensemble_for (F : PathFamily) (hfactor : F.factor ≤ 8)
    (chooseStep : ∀ (J : Type) [Fintype J], F.HasStep J) {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k M : ℕ) (hk : 0<k) (hM : 0<M) :
    ∃ p : Fin M → F.Path, (∀ i, F.depth (p i)=k ∧ (Fintype.card (F.Index (p i)) : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (F.pattern (p i)) t)/(M:ℝ)) ≤
        (1+256*Real.log 2)/k + 2560/M := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  let A := 256*(10*k/M + Real.log 2)/k
  obtain ⟨p,hp,h⟩ := ensemble_from_mesh F hfactor hm hw hmono hi hI k M hk hM A (by
    intro J _ _ t z U ht hz hU hc hlog
    obtain ⟨p,hp,hh⟩ := moment_paths_on_mesh_for F (chooseStep J) k M hk hM t z ht hz U hU hc
    refine ⟨p,hp,fun j => (hh j).trans ?_⟩
    dsimp [A]; gcongr)
  exact ⟨p,hp,fun t ht => (h t ht).trans_eq (by dsimp [A]; field_simp; ring)⟩

/-- The moment ensemble for the original two-colour shuffles. -/
theorem exists_moment_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k M : ℕ) (hk : 0<k) (hM : 0<M) :
    ∃ p : Fin M → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(M:ℝ)) ≤
        (1+256*Real.log 2)/k + 2560/M :=
  exists_moment_ensemble_for shuffleFamily (by norm_num [shuffleFamily]) shuffle_hasStep hm hw hmono hi hI k M hk hM

/-- A linear list of actual depth-k paths controls all heights. -/
theorem exists_linear_ensemble_for (F : PathFamily) (hfactor : F.factor ≤ 8)
    (chooseStep : ∀ (J : Type) [Fintype J], F.HasStep J) {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (128*k) → F.Path, (∀ i, F.depth (p i)=k ∧ (Fintype.card (F.Index (p i)) : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (F.pattern (p i)) t)/(128*(k:ℝ))) ≤ 199/k := by
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨p,hp,h⟩ := exists_moment_ensemble_for F hfactor chooseStep hm hw hmono hi hI k (128*k) hk (by positivity)
  refine ⟨p,hp,fun t ht => ?_⟩
  have hbound := h t ht
  push_cast at hbound
  apply hbound.trans
  calc
    _ = (21+256*Real.log 2)/k := by field_simp; ring
    _ ≤ _ := (div_le_div_iff_of_pos_right hk').mpr (by linarith [Real.log_two_lt_d9])

/-- A linear list of the original two-colour shuffle paths. -/
theorem exists_linear_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (128*k) → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(128*(k:ℝ))) ≤ 199/k :=
  exists_linear_ensemble_for shuffleFamily (by norm_num [shuffleFamily]) shuffle_hasStep hm hw hmono hi hI k hk

/-- Exactly k squared paths control the weighted lengths at all heights. -/
theorem exists_quadratic_ensemble_for (F : PathFamily) (hfactor : F.factor ≤ 8)
    (chooseStep : ∀ (J : Type) [Fintype J], F.HasStep J) {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (k^2) → F.Path, (∀ i, F.depth (p i)=k ∧ (Fintype.card (F.Index (p i)) : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (F.pattern (p i)) t)/(k:ℝ)^2) ≤ 201/k := by
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨p,hp,h⟩ := exists_weighted_ensemble_for F hfactor chooseStep hm hw hmono hi hI k (k^2) hk (by positivity)
    (η:=1/4) (by norm_num) (by norm_num)
  refine ⟨p,hp,fun t ht => ?_⟩
  simpa only [Nat.cast_pow] using (h t ht).trans_eq
    (show _=201/(k:ℝ) by push_cast; field_simp; ring)

/-- The corresponding ensemble for the original two-colour shuffles. -/
theorem exists_quadratic_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (k^2) → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(k:ℝ)^2) ≤ 201/k :=
  exists_quadratic_ensemble_for shuffleFamily (by norm_num [shuffleFamily]) shuffle_hasStep
    hm hw hmono hi hI k hk

/-- A larger quadratic sample recovers the 130/k all-height bound. -/
theorem exists_quadratic_ensemble_130 {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0<k) :
    ∃ p : Fin (5120*k^2) → Path, (∀ i, (p i).depth=k ∧ (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t)*((∑ i, len (p i).pattern t)/(5120*(k:ℝ)^2)) ≤ 130/k := by
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨p,hp,h⟩ := exists_weighted_ensemble hm hw hmono hi hI k (5120*k^2) hk (by positivity)
    (η:=1/256) (by norm_num) (by norm_num)
  refine ⟨p,hp,fun t ht => ?_⟩
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using (h t ht).trans_eq
    (show _=130/(k:ℝ) by push_cast; field_simp; ring)

/-- The original cubic list and the 130/k estimate are also available. -/
theorem exists_cubic_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0 < k) :
    ∃ p : Fin (40*k^3) → Path,
      (∀ i, (Fintype.card (p i).Index : ℝ) ≤ Real.exp (8*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t) * ((∑ i, len (p i).pattern t)/(40*(k:ℝ)^3)) ≤ 130/k := by
  have hkp : (0:ℝ)<k := by exact_mod_cast hk
  obtain ⟨p,hp,h⟩ := exists_weighted_ensemble hm hw hmono hi hI k (40*k^3) hk (by positivity)
    (η:=1/256) (by norm_num) (by norm_num)
  refine ⟨p,fun i => (hp i).2,fun t ht => ?_⟩
  by_cases hs : k≤130
  · have hr := radius_mem_of_interior ht
    have hnorm : (∑ i, len (p i).pattern t)/(40*(k:ℝ)^3) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
        (p i).pattern.section_length_le_one ⟨ht.1.le,ht.2.le⟩)).trans_eq (by simp)
    apply (mul_le_of_le_one_left (by positivity : 0≤(∑ i, len (p i).pattern t)/(40*(k:ℝ)^3))
      (hw _ hr).2).trans (hnorm.trans ?_)
    exact (le_div_iff₀ hkp).mpr (by simpa using (show (k:ℝ)≤130 by exact_mod_cast hs))
  · have h128 : (128:ℝ) ≤ k := by exact_mod_cast (show 128≤k by omega)
    have hbound : 10*(k:ℝ)/((1/256)*(40*k^3)) ≤ 1/(2*k) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith [mul_nonneg (sq_nonneg (k:ℝ)) (sub_nonneg.mpr h128)]
    have he := h t ht
    push_cast at he
    exact he.trans ((add_le_add_left hbound _).trans_eq (by field_simp; ring))

/-- The cubic sample count contributes at most 7k to the logarithmic budget. -/
theorem cubic_size_le_exp (k : ℕ) (hk : 0 < k) : 40*(k:ℝ)^3 ≤ Real.exp (7*k) := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h : (13:ℝ)/5 ≤ Real.exp k := by
    apply le_trans _ (Real.exp_le_exp.mpr hk1)
    linarith [Real.exp_one_gt_d9]
  have hc : (40:ℝ) ≤ (Real.exp k)^4 :=
    (by norm_num : (40:ℝ) ≤ (13/5:ℝ)^4).trans (pow_le_pow_left₀ (by norm_num) h 4)
  have hk' : (k:ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp (k:ℝ)]
  calc
    _ ≤ (Real.exp k)^4 * (Real.exp k)^3 :=
      mul_le_mul hc (pow_le_pow_left₀ (Nat.cast_nonneg _) hk' 3) (by positivity) (by positivity)
    _ = Real.exp (7*k) := by rw [←pow_add,←Real.exp_nat_mul]; norm_num

/-- The exponential budget formulation follows from the cubic ensemble. -/
theorem exists_ensemble {w : ℝ → ℝ} (hm : Measurable w)
    (hw : ∀ r ∈ Ioc (0:ℝ) (1/2), w r ∈ Icc 0 1)
    (hmono : MonotoneOn w (Ioc (0:ℝ) (1/2)))
    (hi : IntegrableOn (fun r => w r/r) (Ioc (0:ℝ) (1/2)))
    (hI : (∫ r in Ioc (0:ℝ) (1/2), w r/r) ≤ 3)
    (k : ℕ) (hk : 0 < k) :
    ∃ M : ℕ, ∃ p : Fin M → Path, k ≤ M ∧ (M:ℝ) ≤ Real.exp (110*k) ∧
      (∀ i, (Fintype.card (p i).Index : ℝ) ≤ Real.exp (100*k)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1, w (radius t) * ((∑ i, len (p i).pattern t)/M) ≤ 130/k := by
  obtain ⟨p,hp,hw'⟩ := exists_cubic_ensemble hm hw hmono hi hI k hk
  refine ⟨40*k^3,p,?_,?_,fun i => (hp i).trans (Real.exp_le_exp.mpr (by linarith)),?_⟩
  · nlinarith [Nat.one_le_iff_ne_zero.mpr hk.ne',Nat.pow_le_pow_right (n:=k) hk (by decide : 1≤3)]
  · push_cast; exact (cubic_size_le_exp k hk).trans (Real.exp_le_exp.mpr (by linarith))
  · simpa using hw'

end
end PermutationStrips.AngularBlock
