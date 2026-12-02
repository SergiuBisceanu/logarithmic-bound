import PermutationStrips.HalfSwapPath
import PermutationStrips.HalfSwapResonance
import PermutationStrips.AngularPathDiagonal

/-! A short list of sliding paths has a common height where its large-scale
red strips return close to their original lattice. -/

open Set MeasureTheory Filter
open scoped BigOperators Topology
namespace PermutationStrips.HalfSwap
open AngularBlock (radius len plateauBase plateauCutoff plateauWeight AdmissibleProfile)
noncomputable section

def Path.scaleAt : (p : Path) → Fin p.depth → ℝ
  | .seed => Fin.elim0
  | .step u _ p => Fin.cases u p.scaleAt

private theorem scale_ge (p : Path) (i : Fin p.depth) : 16 ≤ p.scaleAt i := by
  induction p with
  | seed => exact Fin.elim0 i
  | step u hu p ih => exact Fin.cases hu ih i

private theorem log_budget (p : Path) :
    0 < Fintype.card p.Index ∧ ∑ i, Real.log (p.scaleAt i) ≤ Real.log (Fintype.card p.Index) := by
  induction p with
  | seed => simp [Path.Index,Path.depth]
  | step u hu p ih =>
    have hf : 1 ≤ ⌊u⌋₊ := Nat.floor_pos.mpr (by linarith)
    have arity : u ≤ (4:ℝ)*(⌊u⌋₊-1:ℕ)+2 := by
      rw [Nat.cast_sub hf]; push_cast; linarith [Nat.lt_floor_add_one u]
    have pos : 0 < (Fintype.card p.Index:ℝ) := by exact_mod_cast ih.1
    change 0 < Fintype.card (Child (⌊u⌋₊-1) × p.Index) ∧
      (∑ i : Fin (p.depth+1), Real.log (Fin.cases u p.scaleAt i)) ≤
        Real.log (Fintype.card (Child (⌊u⌋₊-1) × p.Index))
    rw [Fintype.card_prod,card_children]
    constructor
    · exact Nat.mul_pos (by omega) ih.1
    · simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
      rw [Real.log_mul (by linarith : 4*((⌊u⌋₊-1:ℕ):ℝ)+2 ≠ 0) pos.ne']
      exact add_le_add (Real.log_le_log (by linarith) arity) ih.2

private def large (p : Path) (B : ℝ) := Finset.univ.filter fun i => B ≤ p.scaleAt i

private theorem large_count (p : Path) {k m : ℕ} (hm : 0 < m) (hk : 0 < k)
    (budget : (Fintype.card p.Index:ℝ) ≤ Real.exp (8*k)) :
    ((large p (plateauBase m k)).card:ℝ) ≤ 32*m := by
  let B := plateauBase m k
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  have hB : 0 < B := Real.exp_pos _
  have bound : ((large p B).card:ℝ)*Real.log B ≤ Real.log (Fintype.card p.Index) := calc
    _ = ∑ _i ∈ large p B, Real.log B := by simp
    _ ≤ ∑ i ∈ large p B, Real.log (p.scaleAt i) := Finset.sum_le_sum fun i hi =>
      Real.log_le_log hB (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, Real.log (p.scaleAt i) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun i _ _ => Real.log_nonneg (by linarith [scale_ge p i])
    _ ≤ _ := (log_budget p).2
  have hb := bound.trans (Real.log_le_log (by exact_mod_cast (log_budget p).1) budget)
  change ((large p B).card:ℝ)*Real.log B ≤ Real.log (Real.exp (8*k)) at hb
  rw [Real.log_exp, show Real.log B = (k:ℝ)/(4*m) from Real.log_exp _] at hb
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hb
  exact le_of_mul_le_mul_right (by nlinarith only [hb] :
    ((large p B).card:ℝ)*k ≤ (32*m)*k) kp

/-- Under the square budget, only O(m) of the stages can use a scale above B. -/
def PathBudget {M : ℕ} (k : ℕ) (p : Fin M → Path) : Prop :=
  ∀ j, (p j).depth=k ∧ (Fintype.card (p j).Index:ℝ) ≤ Real.exp (8*(k:ℝ))

def weightedMean {M : ℕ} (v : ℝ → ℝ) (p : Fin M → Path) (t : ℝ) :=
  max (v (radius t)) (Real.sqrt (radius t))*((∑ j, len (p j).pattern t)/M)

private theorem seed_length {t : ℝ} (ht : t ∈ Icc 0 1) : len Path.seed.pattern t = 1 := by
  show volume.real (Path.seed.pattern.sectionAt t) = 1
  rw [Pattern.sectionAt_eq _ ht]
  have hz (i : Fin 1) : Pattern.gridStart i=0 := by fin_cases i; simp [Pattern.gridStart]
  simp [Path.Index,Path.pattern,Pattern.equalGrid,Pattern.start,projection,hz]
  change volume.real (⋃ _ : Fin 1, Icc (0:ℝ) 1) = 1
  rw [Set.iUnion_const,Real.volume_real_Icc_of_le (by norm_num)]
  norm_num

private theorem loss_sum (p : Path) {t : ℝ} (ht : t ∈ Icc 0 (1/4)) (cost : ℝ → ℝ)
    (stepLoss : ∀ i : Fin p.depth, ∀ inner : Path, len inner.pattern t -
      len (((shellPattern (p.scaleAt i) (scale_ge p i)).insert inner.pattern)) t ≤ cost (p.scaleAt i)) :
    1 - ∑ i, cost (p.scaleAt i) ≤ len p.pattern t := by
  induction p with
  | seed =>
    have h := seed_length (⟨ht.1,by linarith [ht.2]⟩ : t ∈ Icc 0 1)
    simpa [Path.depth] using h.ge
  | step u hu p ih =>
    have h := ih fun i => stepLoss i.succ
    have d := stepLoss (0 : Fin (p.depth+1)) p
    change len p.pattern t - len ((Path.step u hu p).pattern) t ≤ cost u at d
    change 1 - ∑ i : Fin (p.depth+1), cost (Fin.cases u p.scaleAt i) ≤ _
    simp only [Fin.sum_univ_succ,Fin.cases_zero,Fin.cases_succ]
    linarith

private theorem common_height {m k M : ℕ} (hm : 0 < m) (hk : 32768*m^2 ≤ k)
    (p : Fin M → Path) (hp : PathBudget k p)
    (short : 128*(m:ℝ)^2*Real.log (4096*(m:ℝ))*M ≤ k) :
    ∃ t ∈ Ioo (0:ℝ) 1, (m:ℝ)/k ≤ plateauWeight m k (radius t) ∧
      ∀ j, 1/2 ≤ len (p j).pattern t := by
  classical
  let B := plateauBase m k
  let T := plateauCutoff m k
  let L := 4096*m
  let J := (j : Fin M) × ↥(large (p j) B)
  have kp : 0 < k := lt_of_lt_of_le (by positivity) hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have m1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have bp : 0 < B := Real.exp_pos _
  have big : 1024*(k:ℝ) ≤ B := AngularBlock.plateauBase_lower hm hk
  have tp : 0 < T := Real.exp_pos _
  have cancel : T*B^4=1 := AngularBlock.plateauCutoff_mul_base_pow _ _
  have lp : 0 < L := Nat.mul_pos (by decide) hm
  have lc : (L:ℝ) = 4096*(m:ℝ) := by simp [L]
  have dims : (Fintype.card J:ℝ) ≤ 32*m*M := by
    dsimp only [J]; rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _j : Fin M, 32*(m:ℝ) := Finset.sum_le_sum fun j _ => by
        simpa only [Fintype.card_coe] using large_count (p j) hm kp (hp j).2
      _ = _ := by simp; ring
  have boxes : (L:ℝ)^Fintype.card J ≤ B := by
    rw [show (L:ℝ)^Fintype.card J = Real.exp ((Fintype.card J:ℝ)*Real.log L) by
      rw [Real.exp_nat_mul,Real.exp_log (by exact_mod_cast lp : (0:ℝ) < L)]]
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0<4*(m:ℝ))).mpr
    calc
      _ ≤ (32*(m:ℝ)*M)*Real.log L*(4*m) := by gcongr
      _ = 128*(m:ℝ)^2*Real.log (4096*(m:ℝ))*M := by rw [lc]; ring
      _ ≤ _ := short
  obtain ⟨q,hq,upper,phases⟩ := Shuffle.exists_simultaneous_approx
    (fun j : J => (p j.1).scaleAt j.2.val*T) L lp
  let t := (q:ℝ)*T
  have tlo : T ≤ t := le_mul_of_one_le_left tp.le (by exact_mod_cast hq)
  have tpos := tp.trans_le tlo
  have tb : t*B^3 ≤ 1 := calc
    _ ≤ (B*T)*B^3 := by
      dsimp only [t]; gcongr; exact (by exact_mod_cast upper : (q:ℝ) ≤ (L:ℝ)^Fintype.card J).trans boxes
    _ = T*B^4 := by ring
    _ = 1 := cancel
  have b1 : 1 ≤ B := by linarith
  have tb2 : t*B^2 ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b1 (by decide : 2≤3)) tpos.le).trans tb
  have tB : t*B ≤ 1/B := (le_div_iff₀ bp).mpr (by nlinarith only [tb2])
  have tsmall : t ≤ 1/B := (le_mul_of_one_le_right tpos.le b1).trans tB
  have ht : t ∈ Icc 0 (1/4) := ⟨tpos.le,tsmall.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  have rad : radius t = t := min_eq_left (by linarith [ht.2])
  refine ⟨t,⟨tpos,by linarith [ht.2]⟩,AngularBlock.plateauWeight_ge (by rw [rad]; exact tlo),fun j => ?_⟩
  let ε := 1/(4096*(m:ℝ))
  have ep : ε ∈ Icc 0 (1/8) := ⟨by dsimp [ε]; positivity,
    one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  let small := 8*B*t
  let bigLoss := 9*(t+ε+1/B)
  let c (u : ℝ) := if B≤u then bigLoss else small
  have loss := loss_sum (p j) ht c (fun i inner => by
    dsimp only [c]
    split_ifs with h
    · let idx : J := ⟨j,⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩⟩
      obtain ⟨z,hz⟩ := phases idx
      have phase : |(p j).scaleAt i*t-z| ≤ ε := by
        simpa only [idx,t,ε,lc,mul_left_comm,mul_comm,mul_assoc] using hz
      have s := insertion_loss_aligned inner.pattern ((p j).scaleAt i) (scale_ge (p j) i) ht ep z phase
      dsimp [bigLoss]; linarith [one_div_le_one_div_of_le bp h]
    · have s := insertion_loss_small inner.pattern ((p j).scaleAt i) (scale_ge (p j) i) ht
      exact s.trans (mul_le_mul_of_nonneg_right (by linarith [lt_of_not_ge h]) ht.1))
  let d : ℝ := (large (p j) B).card
  have summed : (∑ i, c ((p j).scaleAt i)) ≤ k*small+d*bigLoss := calc
    _ ≤ ∑ i, (small + if B ≤ (p j).scaleAt i then bigLoss else 0) := by
      apply Finset.sum_le_sum
      intro i _; dsimp only [c]; split_ifs <;> linarith [show 0≤small by dsimp [small]; positivity]
    _ = _ := by simp [Finset.sum_add_distrib,← Finset.sum_filter,large,d,(hp j).1]
  have dm : d ≤ 32*m := large_count (p j) hm kp (hp j).2
  have dk : d ≤ (k:ℝ) := by
    dsimp [d]; exact_mod_cast (Finset.card_le_univ (large (p j) B)).trans_eq (by simp [(hp j).1])
  have dp : 0 ≤ d := Nat.cast_nonneg _
  have kb : (k:ℝ)*(1/B) ≤ 1/1024 := by
    rw [mul_one_div,div_le_div_iff₀ bp (by norm_num)]; linarith
  have db := (mul_le_mul_of_nonneg_right dk (by positivity : 0≤1/B)).trans kb
  have de : d*ε ≤ 1/128 := calc
    _ ≤ (32*(m:ℝ))*ε := mul_le_mul_of_nonneg_right dm ep.1
    _ = _ := by dsimp [ε]; field_simp; ring
  have kt := (mul_le_mul_of_nonneg_left tB (Nat.cast_nonneg k)).trans kb
  have dt := (mul_le_mul_of_nonneg_left tsmall dp).trans db
  dsimp only [small,bigLoss] at summed
  nlinarith only [loss,summed,kt,dt,de,db]

/-- Linear many sliding paths are necessary in the worst case, before packing. -/
theorem exists_hard_profile (C : ℝ) :
    ∃ c : ℝ, 0<c ∧ ∀ᶠ k : ℕ in atTop, ∃ v, AdmissibleProfile v ∧
      ∀ M : ℕ, 0<M → (M:ℝ) ≤ c*k → ∀ p : Fin M → Path, PathBudget k p →
        ∃ t ∈ Ioo (0:ℝ) 1, C/k < weightedMean v p t :=
  AngularBlock.hard_profile_of_plateau (@PathBudget) (fun p t => len p.pattern t)
    (fun hm hk => common_height hm hk) C

theorem fixed_profile_obstruction (M : ℕ → ℕ)
    (small : Tendsto (fun k : ℕ => (M k:ℝ)/(k:ℝ)) atTop (𝓝 0)) :
    ∃ v, AdmissibleProfile v ∧ ∀ j : ℕ, ∃ k > j, ∀ N : ℕ, 0<N → N ≤ M k →
      ∀ p : Fin N → Path, PathBudget k p →
        ∃ t ∈ Ioo (0:ℝ) 1, (j:ℝ)/k < weightedMean v p t :=
  AngularBlock.fixed_obstruction_of_hard_profile (@PathBudget) (fun p t => len p.pattern t)
    (fun _ _ => measureReal_nonneg) exists_hard_profile M small

end
end PermutationStrips.HalfSwap
