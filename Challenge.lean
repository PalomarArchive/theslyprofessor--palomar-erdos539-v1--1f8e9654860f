module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Defs

/-!
# Erdos Problem #539: Sharp Lower Bound on Cofactor Sets (`4 * |A| ≤ (|Q(A)| + 1)^2`)

For a finite set `A` of positive integers, the cofactor set is
`Q(A) = {a / gcd(a, b) : a, b ∈ A}` (`cofactorSet A`), and Erdos Problem #539 asks
for the minimum size `h(n) = min_{|A| = n} |Q(A)|`.

This challenge declares `cofactorSet` and two compared theorems:
- `Erdos539.erdos539_full_book_theorem`:
  `4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2` for every finite set `A` of positive integers.
- `Erdos539.erdos539_ceil_two_sqrt`:
  `Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card` whenever `1 ≤ A.card`.

These improve the classical Erdos-Szemeredi (1973) / Granville-Roesler (1999) lower bound
`h(n) ≥ (1 + sqrt(8n - 7)) / 2` by an asymptotic factor of `sqrt(2)`.
-/

namespace Erdos539

/-- Exact textbook definition of the Erdos #539 cofactor set:
`Q(A) = {a / gcd(a, b) : a, b ∈ A}`. -/
@[expose] public def cofactorSet (A : Finset ℕ) : Finset ℕ :=
  (A.product A).image (fun p => p.1 / Nat.gcd p.1 p.2)

/-- Main quadratic lower bound for Erdos Problem #539:
for every finite set `A : Finset ℕ` of positive integers (`∀ a ∈ A, 0 < a`),
`4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2`. -/
public theorem erdos539_full_book_theorem (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2 := by
  sorry

/-- Ceiling square-root lower bound for Erdos Problem #539:
for every nonempty finite set `A : Finset ℕ` of positive integers,
`Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card`. -/
public theorem erdos539_ceil_two_sqrt (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hcard : 1 ≤ A.card) :
    Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card := by
  sorry

end Erdos539
