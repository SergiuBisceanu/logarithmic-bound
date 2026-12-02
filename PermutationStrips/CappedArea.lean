import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A bounded reciprocal-area potential charges the final step in exactly the
same way as every earlier step. -/

namespace PermutationStrips.CappedArea

/-- Up to the target area ε, reciprocal area with a floor ε still pays for a step. -/
theorem capped_gain {a b ε d C : ℝ} (hε : 0 < ε) (ha : ε ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hC : 0 < C) (h : a ^ 2 * d ≤ C * (a - b)) :
    d ≤ 4*C/(b+ε) - 4*C/(a+ε) := by
  have hba : b ≤ a := by
    by_contra! hn
    have := mul_neg_of_pos_of_neg hC (sub_neg.mpr hn)
    linarith [mul_nonneg (sq_nonneg a) hd]
  have hbε : 0 < b+ε := by linarith
  have haε : 0 < a+ε := by linarith
  have hprod : (b+ε)*(a+ε) ≤ (2*a)*(2*a) :=
    mul_le_mul (by linarith) (by linarith) haε.le (by linarith)
  rw [div_sub_div _ _ hbε.ne' haε.ne', le_div_iff₀ (mul_pos hbε haε)]
  nlinarith [mul_le_mul_of_nonneg_left hprod hd]

/-- Deterministic descent on any collection of states, e.g. finite patterns.
A saving of area squared per unit cost reaches ε with log size at most 4 C/ε. -/
theorem reach {S : Type*} (area logSize : S → ℝ) (start : S)
    (hnonneg : ∀ s, 0 ≤ area s) (hstart : logSize start = 0)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (step : ∀ s, ε < area s → ∃ t d, 1 ≤ d ∧ logSize t ≤ logSize s+d ∧
        (area s)^2*d ≤ C*(area s-area t)) :
    ∃ s, area s ≤ ε ∧ logSize s ≤ 4*C/ε := by
  let φ (s : S) := 4*C/(area s+ε)
  have cap (s : S) : φ s ≤ 4*C/ε :=
    div_le_div_of_nonneg_left (by positivity) hε (by linarith [hnonneg s])
  by_contra! no
  have iter : ∀ j : ℕ, ∃ s, logSize s ≤ φ s ∧ (j:ℝ) ≤ φ s := by
    intro j
    induction j with
    | zero =>
      have hp : 0 ≤ φ start := by
        dsimp [φ]
        exact div_nonneg (by positivity) (by linarith [hnonneg start])
      exact ⟨start, hstart ▸ hp, by simpa using hp⟩
    | succ j ih =>
      obtain ⟨s, hs, hj⟩ := ih
      have ha : ε < area s := by
        by_contra! hsmall
        exact (no s hsmall).not_ge (hs.trans (cap s))
      obtain ⟨t, d, hd, ht, hgain⟩ := step s ha
      have hφ : d ≤ φ t - φ s :=
        capped_gain hε ha.le (hnonneg t) (by linarith) hC hgain
      refine ⟨t, by linarith, ?_⟩
      push_cast
      linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (4*C/ε)
  obtain ⟨s,_,hs⟩ := iter j
  exact hj.not_ge (hs.trans (cap s))

end PermutationStrips.CappedArea
