import PermutationStrips.HalfSwapAngular

/-! A sliding path records every width used in a succession of half-swaps. -/

namespace PermutationStrips.HalfSwap
noncomputable section

inductive Path where
  | seed
  | step (u : ℝ) (hu : 16 ≤ u) (inner : Path)

def Path.depth : Path → ℕ
  | .seed => 0
  | .step _ _ p => p.depth + 1

def Path.Index : Path → Type
  | .seed => Fin 1
  | .step u _ p => Child (⌊u⌋₊ - 1) × p.Index

instance Path.fintype : (p : Path) → Fintype p.Index
  | .seed => (inferInstance : Fintype (Fin 1))
  | .step u _ p =>
    letI := Path.fintype p
    (inferInstance : Fintype (Child (⌊u⌋₊ - 1) × p.Index))

def Path.pattern : (p : Path) → Pattern p.Index
  | .seed => Pattern.equalGrid (n := 1) (by decide) (Equiv.refl _)
  | .step u hu p => (shellPattern u hu).insert p.pattern

end
end PermutationStrips.HalfSwap
