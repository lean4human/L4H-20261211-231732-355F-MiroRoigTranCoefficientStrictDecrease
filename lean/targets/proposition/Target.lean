import Mathlib

def wishpool_target_prop : Prop :=
  let coefficient : ℕ → ℤ := fun n =>
    (Finset.range (n + 1)).sum fun k =>
      (-1 : ℤ) ^ k * (Nat.choose (2 * n + 2) k : ℤ) *
        (2 * (n : ℤ) ^ 2 - 1 - (2 * (n : ℤ) - 1) * (k : ℤ)) ^ (2 * n - 1)
  ∀ n : ℕ, 2 ≤ n → coefficient (n + 1) < coefficient n
