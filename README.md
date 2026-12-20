# palomar-erdos539-v1

Palomar-ready Lean 4.36.0 + Mathlib formalization of the Erdos Problem #539 cofactor-set lower bound (`Erdos539.erdos539_full_book_theorem` and `Erdos539.erdos539_ceil_two_sqrt`).

For every finite set `A : Finset ℕ` of positive integers (`∀ a ∈ A, 0 < a`), let
`cofactorSet A = (A.product A).image (fun p => p.1 / Nat.gcd p.1 p.2)`.
`Solution.lean` proves without importing `Challenge.lean`, with zero `sorry`, zero `admit`, zero `native_decide`, and only standard axioms `[propext, Classical.choice, Quot.sound]`:

- `Erdos539.erdos539_full_book_theorem`: `4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2`
- `Erdos539.erdos539_ceil_two_sqrt`: `1 ≤ A.card → Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card`
