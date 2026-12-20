module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Erdos Problem #539: Complete Lean 4 Proof (`4 * |A| ≤ (|Q(A)| + 1)^2` and `h(n) ≥ ⌈2 √n⌉ - 1`)

Self-contained Lean 4.36.0 + Mathlib proof (zero `sorry`, zero `admit`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only) of:
- `Erdos539.erdos539_full_book_theorem`:
  `4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2`
- `Erdos539.erdos539_ceil_two_sqrt`:
  `Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card` (for `1 ≤ A.card`)

Does not import `Challenge.lean`.
-/

open scoped BigOperators
open Finset Set

namespace Erdos539

/-! =========================================================================
    SECTION 1: ERDOS #539  -  COFACTOR SET, 2-PATH LEMMA & INDUCTIVE SUM THEOREM
    ========================================================================= -/

/-- Exact textbook definition of the Erdos #539 cofactor set:
`Q(A) = {a / gcd(a, b) : a, b ∈ A}`. -/
@[expose] public def cofactorSet (A : Finset ℕ) : Finset ℕ :=
  (A.product A).image (fun p => p.1 / Nat.gcd p.1 p.2)

lemma mem_cofactorSet_of_mem {A : Finset ℕ} {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    a / Nat.gcd a b ∈ cofactorSet A := by
  unfold cofactorSet
  exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

lemma one_mem_cofactorSet_of_nonempty {A : Finset ℕ} (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) : 1 ∈ cofactorSet A := by
  rcases hA with ⟨a, ha⟩
  have h1 : a / Nat.gcd a a = 1 := by
    rw [Nat.gcd_self]
    exact Nat.div_self (hpos a ha)
  rw [← h1]
  exact mem_cofactorSet_of_mem ha ha

lemma pos_of_mem_cofactorSet {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) {q : ℕ}
    (hq : q ∈ cofactorSet A) : 0 < q := by
  unfold cofactorSet at hq
  rcases Finset.mem_image.mp hq with ⟨⟨a, b⟩, hab, rfl⟩
  rcases Finset.mem_product.mp hab with ⟨ha, _⟩
  have ha_pos : 0 < a := hpos a ha
  have hg_le : Nat.gcd a b ≤ a := Nat.le_of_dvd ha_pos (Nat.gcd_dvd_left a b)
  have hg_pos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha_pos
  exact Nat.div_pos hg_le hg_pos

/-- Lowest-terms uniqueness: if `a * q = b * p` with `Nat.Coprime p q` and `a, b > 0`,
then `a / gcd(a, b) = p` and `b / gcd(a, b) = q`. -/
lemma coprime_ratio_unique {a b p q : ℕ} (ha : 0 < a) (_hb : 0 < b)
    (hcop : Nat.Coprime p q) (heq : a * q = b * p) :
    a / Nat.gcd a b = p ∧ b / Nat.gcd a b = q := by
  set g := Nat.gcd a b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  set p' := a / g
  set q' := b / g
  have ha_eq : p' * g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb_eq : q' * g = b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hcop' : Nat.Coprime p' q' := Nat.coprime_div_gcd_div_gcd hg
  have hmul : p' * q = q' * p := by
    have h1 : (p' * q) * g = (q' * p) * g := by
      calc (p' * q) * g = (p' * g) * q := by ring
      _ = a * q := by rw [ha_eq]
      _ = b * p := heq
      _ = (q' * g) * p := by rw [hb_eq]
      _ = (q' * p) * g := by ring
    exact Nat.eq_of_mul_eq_mul_right hg h1
  have hp' : p' = p := by
    apply Nat.dvd_antisymm
    · exact hcop'.dvd_of_dvd_mul_left ⟨q, hmul.symm⟩
    · exact hcop.dvd_of_dvd_mul_left ⟨q', by linarith⟩
  have hq' : q' = q := by
    apply Nat.dvd_antisymm
    · exact hcop'.symm.dvd_of_dvd_mul_left ⟨p, hmul⟩
    · exact hcop.symm.dvd_of_dvd_mul_left ⟨p', by linarith⟩
  exact ⟨hp', hq'⟩

/-- **Lemma 2.1 (2-Path Coprime Multiplication Lemma)**:
If `a_r / a_1 = u / v` and `a_s / a_1 = v / w` in lowest terms (from `gcd`),
then `a_r / gcd(a_r, a_s) = u * w` and `a_s / gcd(a_r, a_s) = v ^ 2`. -/
theorem erdos539_two_path_coprime_mul {a₁ aᵣ aₛ u v w : ℕ}
    (ha₁ : 0 < a₁) (haᵣ : 0 < aᵣ) (haₛ : 0 < aₛ)
    (hu : aᵣ / Nat.gcd aᵣ a₁ = u) (hv₁ : a₁ / Nat.gcd aᵣ a₁ = v)
    (hv₂ : aₛ / Nat.gcd aₛ a₁ = v) (hw : a₁ / Nat.gcd aₛ a₁ = w) :
    aᵣ / Nat.gcd aᵣ aₛ = u * w ∧ aₛ / Nat.gcd aᵣ aₛ = v ^ 2 := by
  have hg₁ : 0 < Nat.gcd aᵣ a₁ := Nat.gcd_pos_of_pos_right aᵣ ha₁
  have hg₂ : 0 < Nat.gcd aₛ a₁ := Nat.gcd_pos_of_pos_right aₛ ha₁
  have hcop_uv : Nat.Coprime u v := by
    rw [← hu, ← hv₁]
    exact Nat.coprime_div_gcd_div_gcd hg₁
  have hcop_vw : Nat.Coprime v w := by
    rw [← hv₂, ← hw]
    exact Nat.coprime_div_gcd_div_gcd hg₂
  have hcop_final : Nat.Coprime (u * w) (v ^ 2) := by
    have h1 : Nat.Coprime (u * w) v := hcop_uv.mul_left hcop_vw.symm
    rw [sq]
    exact h1.mul_right h1
  have hr_eq : aᵣ * v = a₁ * u := by
    have h1 : u * Nat.gcd aᵣ a₁ = aᵣ := by rw [← hu]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left aᵣ a₁)
    have h2 : v * Nat.gcd aᵣ a₁ = a₁ := by rw [← hv₁]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right aᵣ a₁)
    calc aᵣ * v = (u * Nat.gcd aᵣ a₁) * v := by rw [h1]
    _ = (v * Nat.gcd aᵣ a₁) * u := by ring
    _ = a₁ * u := by rw [h2]
  have hs_eq : aₛ * w = a₁ * v := by
    have h1 : v * Nat.gcd aₛ a₁ = aₛ := by rw [← hv₂]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left aₛ a₁)
    have h2 : w * Nat.gcd aₛ a₁ = a₁ := by rw [← hw]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right aₛ a₁)
    calc aₛ * w = (v * Nat.gcd aₛ a₁) * w := by rw [h1]
    _ = (w * Nat.gcd aₛ a₁) * v := by ring
    _ = a₁ * v := by rw [h2]
  have hcross : aᵣ * v ^ 2 = aₛ * (u * w) := by
    calc aᵣ * v ^ 2 = (aᵣ * v) * v := by ring
    _ = (a₁ * u) * v := by rw [hr_eq]
    _ = (a₁ * v) * u := by ring
    _ = (aₛ * w) * u := by rw [← hs_eq]
    _ = aₛ * (u * w) := by ring
  exact coprime_ratio_unique haᵣ haₛ hcop_final hcross

/-- Exact `cofactorSet` membership form of the 2-Path Coprime Multiplication Lemma. -/
theorem erdos539_two_path_mem_cofactorSet {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a)
    {a₁ aᵣ aₛ u v w : ℕ} (ha₁ : a₁ ∈ A) (haᵣ : aᵣ ∈ A) (haₛ : aₛ ∈ A)
    (hu : aᵣ / Nat.gcd aᵣ a₁ = u) (hv₁ : a₁ / Nat.gcd aᵣ a₁ = v)
    (hv₂ : aₛ / Nat.gcd aₛ a₁ = v) (hw : a₁ / Nat.gcd aₛ a₁ = w) :
    u * w ∈ cofactorSet A ∧ v ^ 2 ∈ cofactorSet A := by
  have ⟨h1, h2⟩ := erdos539_two_path_coprime_mul (hpos a₁ ha₁) (hpos aᵣ haᵣ) (hpos aₛ haₛ)
    hu hv₁ hv₂ hw
  constructor
  · rw [← h1]
    exact mem_cofactorSet_of_mem haᵣ haₛ
  · rw [← h2, Nat.gcd_comm]
    exact mem_cofactorSet_of_mem haₛ haᵣ

/-- 0-indexed degree-index condition `(†)`:
`x_i ≤ |{j < i : x_j ≤ M - 1 - i}|` for all `i < M`. -/
def DegIdxCond (M : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i < M, x i ≤ ((Finset.range i).filter (fun j => x j ≤ M - 1 - i)).card

/-- 1-indexed degree-index condition `(†)`:
`x_i ≤ |{j ∈ {1, ..., i - 1} : x_j ≤ M - i}|` for all `i ∈ {1, ..., M}`. -/
def DegIdxCond1 (M : ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 M, x i ≤ ((Finset.Icc 1 (i - 1)).filter (fun j => x j ≤ M - i)).card

private lemma filter_range_succ_shift (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    ((Finset.range (k + 1)).filter P).card ≤
      1 + ((Finset.range k).filter (fun r => P (r + 1))).card := by
  have hsub : (Finset.range (k + 1)).filter P ⊆
      insert 0 (((Finset.range k).filter (fun r => P (r + 1))).image (fun r : ℕ => r + 1)) := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hj_lt, hPj⟩
    rw [Finset.mem_range] at hj_lt
    cases j with
    | zero => exact Finset.mem_insert_self 0 _
    | succ r =>
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hPj⟩, rfl⟩
  calc ((Finset.range (k + 1)).filter P).card
      ≤ (insert 0 (((Finset.range k).filter (fun r => P (r + 1))).image (fun r : ℕ => r + 1))).card :=
        Finset.card_le_card hsub
    _ ≤ (((Finset.range k).filter (fun r => P (r + 1))).image (fun r : ℕ => r + 1)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ((Finset.range k).filter (fun r => P (r + 1))).card + 1 :=
        Nat.add_le_add_right Finset.card_image_le 1
    _ = 1 + ((Finset.range k).filter (fun r => P (r + 1))).card := Nat.add_comm _ _

/-- **Lemma 2.3 (Step-2 Inductive Sum Theorem, 0-indexed)**:
Every sequence `x : ℕ → ℕ` satisfying `(†)` obeys `4 * ∑_{i < M} x_i ≤ M ^ 2`. -/
theorem erdos539_inductive_sum_four_mul_le_sq :
    ∀ (M : ℕ) (x : ℕ → ℕ), DegIdxCond M x → 4 * (∑ i ∈ Finset.range M, x i) ≤ M ^ 2 := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro x hx
    match M with
    | 0 => simp
    | 1 =>
      have hx0 : x 0 ≤ 0 := by simpa using hx 0 (by omega)
      have hx0' : x 0 = 0 := Nat.eq_zero_of_le_zero hx0
      simp [hx0']
    | M' + 2 =>
      let y : ℕ → ℕ := fun k => x (k + 1) - 1
      have hy : DegIdxCond M' y := by
        intro k hk
        by_cases hxk : x (k + 1) = 0
        · simp [y, hxk]
        · have h1 := hx (k + 1) (by omega)
          have h2 := filter_range_succ_shift (fun j => x j ≤ M' + 2 - 1 - (k + 1)) k
          have hsub : (Finset.range k).filter (fun r => x (r + 1) ≤ M' + 2 - 1 - (k + 1)) ⊆
              (Finset.range k).filter (fun r => y r ≤ M' - 1 - k) := by
            intro r hr
            rcases Finset.mem_filter.mp hr with ⟨hr_lt, hxr⟩
            refine Finset.mem_filter.mpr ⟨hr_lt, ?_⟩
            dsimp only [y]
            omega
          have h3 := Finset.card_le_card hsub
          dsimp only [y] at h3 ⊢
          omega
      have hih : 4 * (∑ k ∈ Finset.range M', y k) ≤ M' ^ 2 := ih M' (by omega) y hy
      have hx0 : x 0 = 0 := by
        have h0 := hx 0 (by omega)
        simp at h0
        exact h0
      have hx_last : x (M' + 1) ≤ 1 + ((Finset.range M').filter (fun r => x (r + 1) = 0)).card := by
        have h1 := hx (M' + 1) (by omega)
        have h2 := filter_range_succ_shift (fun j => x j ≤ M' + 2 - 1 - (M' + 1)) M'
        have heq : (Finset.range M').filter (fun r => x (r + 1) ≤ M' + 2 - 1 - (M' + 1)) =
            (Finset.range M').filter (fun r => x (r + 1) = 0) := by
          ext r
          simp only [Finset.mem_filter]
          constructor <;> intro ⟨hr1, hr2⟩ <;> exact ⟨hr1, by omega⟩
        rw [heq] at h2
        omega
      have hmid : (∑ r ∈ Finset.range M', x (r + 1)) +
          ((Finset.range M').filter (fun r => x (r + 1) = 0)).card =
          (∑ r ∈ Finset.range M', y r) + M' := by
        have hZ : ((Finset.range M').filter (fun r => x (r + 1) = 0)).card =
            ∑ r ∈ Finset.range M', if x (r + 1) = 0 then 1 else 0 := by
          rw [Finset.card_filter]
        have hadd : (∑ r ∈ Finset.range M', y r) + M' =
            ∑ r ∈ Finset.range M', (y r + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        rw [hZ, ← Finset.sum_add_distrib, hadd]
        apply Finset.sum_congr rfl
        intro r _
        dsimp only [y]
        split_ifs <;> omega
      have hsum_split : ∑ i ∈ Finset.range (M' + 2), x i =
          x 0 + (∑ r ∈ Finset.range M', x (r + 1)) + x (M' + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        ring
      have hsum_le : ∑ i ∈ Finset.range (M' + 2), x i ≤ (∑ r ∈ Finset.range M', y r) + M' + 1 := by
        omega
      nlinarith

/-- Division form of the Step-2 Inductive Sum Theorem: `∑_{i < M} x_i ≤ M ^ 2 / 4`. -/
theorem erdos539_inductive_sum_le_sq_div_four (M : ℕ) (x : ℕ → ℕ) (hx : DegIdxCond M x) :
    ∑ i ∈ Finset.range M, x i ≤ M ^ 2 / 4 := by
  have h := erdos539_inductive_sum_four_mul_le_sq M x hx
  omega

/-- 1-indexed corollary of the Step-2 Inductive Sum Theorem:
`∑_{i = 1}^M x_i ≤ M ^ 2 / 4`. -/
theorem erdos539_inductive_sum_one_indexed (M : ℕ) (x : ℕ → ℕ) (hx : DegIdxCond1 M x) :
    ∑ i ∈ Finset.Icc 1 M, x i ≤ M ^ 2 / 4 := by
  let x₀ : ℕ → ℕ := fun i => x (i + 1)
  have hx₀ : DegIdxCond M x₀ := by
    intro i hi
    have h1 := hx (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    dsimp only [x₀]
    have hcard : ((Finset.Icc 1 (i + 1 - 1)).filter (fun j => x j ≤ M - (i + 1))).card ≤
        ((Finset.range i).filter (fun j => x (j + 1) ≤ M - 1 - i)).card := by
      refine Finset.card_le_card_of_injOn (fun j => j - 1) ?_ ?_
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj_icc, hxj⟩
        rcases Finset.mem_Icc.mp hj_icc with ⟨hj1, hji⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega), ?_⟩
        dsimp only
        have hj_eq : j - 1 + 1 = j := by omega
        rw [hj_eq]
        omega
      · intro a ha b hb hab
        rcases Finset.mem_filter.mp ha with ⟨ha_icc, _⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_icc, _⟩
        rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, _⟩
        rcases Finset.mem_Icc.mp hb_icc with ⟨hb1, _⟩
        dsimp only at hab
        omega
    exact le_trans h1 hcard
  have hsum_eq : ∑ i ∈ Finset.Icc 1 M, x i = ∑ i ∈ Finset.range M, x₀ i := by
    refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨h1, h2⟩
      exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab
      rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
      rcases Finset.mem_Icc.mp hb with ⟨hb1, _⟩
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      rcases Finset.mem_Icc.mp hi with ⟨h1, _⟩
      dsimp only [x₀]
      have : i - 1 + 1 = i := by omega
      rw [this]
  rw [hsum_eq]
  exact erdos539_inductive_sum_le_sq_div_four M x₀ hx₀

/-! =========================================================================
    SECTION 2: ERDOS #539  -  MAIN END-TO-END THEOREM & 53-YEAR BEAT
    ========================================================================= -/

/-- **Degree-Index Inequality (`Lemma 2.2`) directly from a finite set `A ⊂ ℤ_{>0}`**:
Given a nonempty `A : Finset ℕ` of positive integers, setting `M = (cofactorSet A).card - 1`,
there exists a sequence `x : ℕ → ℕ` satisfying `DegIdxCond M x` such that
`A.card ≤ (cofactorSet A).card + ∑ i ∈ Finset.range M, x i`. -/
theorem erdos539_degree_index_inequality (A : Finset ℕ) (hA : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) :
    ∃ x : ℕ → ℕ,
      DegIdxCond ((cofactorSet A).card - 1) x ∧
      A.card ≤ (cofactorSet A).card + ∑ i ∈ Finset.range ((cofactorSet A).card - 1), x i := by
  classical
  set a₁ := A.min' hA
  have ha₁_mem : a₁ ∈ A := Finset.min'_mem A hA
  have ha₁_pos : 0 < a₁ := hpos a₁ ha₁_mem
  have ha₁_le : ∀ a ∈ A, a₁ ≤ a := fun a ha => Finset.min'_le A a ha
  set Q := cofactorSet A
  have h1Q : 1 ∈ Q := one_mem_cofactorSet_of_nonempty hA hpos
  set Q' := Q.erase 1
  set M := Q.card - 1
  have hQ'_card : Q'.card = M := Finset.card_erase_of_mem h1Q
  have hQ'_ge2 : ∀ q ∈ Q', 2 ≤ q := by
    intro q hq
    have hqQ : q ∈ Q := Finset.mem_of_mem_erase hq
    have hq1 : q ≠ 1 := Finset.ne_of_mem_erase hq
    have hqp : 0 < q := pos_of_mem_cofactorSet hpos hqQ
    omega
  -- Strictly increasing enumeration of Q' = {q_2 < q_3 < ... < q_m}
  let qIso : Fin M ≃o Q' := Q'.orderIsoOfFin hQ'_card
  let qVal : Fin M → ℕ := fun i => (qIso i).val
  have hqVal_strict : StrictMono qVal := fun i j hij => qIso.strictMono hij
  have hqVal_mem : ∀ i : Fin M, qVal i ∈ Q' := fun i => (qIso i).property
  have hqVal_ge2 : ∀ i : Fin M, 2 ≤ qVal i := fun i => hQ'_ge2 (qVal i) (hqVal_mem i)
  -- Partition A' = A.erase a₁ into v = 1 and v ≥ 2
  set A' := A.erase a₁
  have hA_card : A.card = 1 + A'.card := by
    have h1 : A'.card + 1 = A.card := Finset.card_erase_add_one ha₁_mem
    omega
  set A_one := A'.filter (fun a => a₁ / Nat.gcd a a₁ = 1)
  set A_gt := A'.filter (fun a => a₁ / Nat.gcd a a₁ ≠ 1)
  have hA'_split : A'.card = A_one.card + A_gt.card := by
    have hunion : A' = A_one ∪ A_gt := by
      ext a
      simp only [A_one, A_gt, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint A_one A_gt := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Basic ratio properties for every a ∈ A'
  have hratio_props : ∀ a ∈ A',
      a / Nat.gcd a a₁ ∈ Q' ∧
      a₁ / Nat.gcd a a₁ ∈ Q ∧
      a₁ / Nat.gcd a a₁ < a / Nat.gcd a a₁ ∧
      0 < a₁ / Nat.gcd a a₁ := by
    intro a ha
    have haA : a ∈ A := Finset.mem_of_mem_erase ha
    have hane : a ≠ a₁ := Finset.ne_of_mem_erase ha
    have ha_gt : a₁ < a := lt_of_le_of_ne (ha₁_le a haA) hane.symm
    have hg : 0 < Nat.gcd a a₁ := Nat.gcd_pos_of_pos_right a ha₁_pos
    have huQ : a / Nat.gcd a a₁ ∈ Q := mem_cofactorSet_of_mem haA ha₁_mem
    have hvQ : a₁ / Nat.gcd a a₁ ∈ Q := by
      rw [Nat.gcd_comm]
      exact mem_cofactorSet_of_mem ha₁_mem haA
    have hv_pos : 0 < a₁ / Nat.gcd a a₁ := pos_of_mem_cofactorSet hpos hvQ
    have hlt : a₁ / Nat.gcd a a₁ < a / Nat.gcd a a₁ := by
      have h1 : (a₁ / Nat.gcd a a₁) * Nat.gcd a a₁ = a₁ := Nat.div_mul_cancel (Nat.gcd_dvd_right a a₁)
      have h2 : (a / Nat.gcd a a₁) * Nat.gcd a a₁ = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a a₁)
      nlinarith
    have huQ' : a / Nat.gcd a a₁ ∈ Q' := Finset.mem_erase.mpr ⟨by omega, huQ⟩
    exact ⟨huQ', hvQ, hlt, hv_pos⟩
  -- Injectivity of a ↦ (a / gcd a a₁, a₁ / gcd a a₁) on A'
  have hratio_inj : ∀ a ∈ A', ∀ b ∈ A',
      a / Nat.gcd a a₁ = b / Nat.gcd b a₁ →
      a₁ / Nat.gcd a a₁ = a₁ / Nat.gcd b a₁ → a = b := by
    intro a ha b hb hu hv
    have hv_pos : 0 < a₁ / Nat.gcd a a₁ := (hratio_props a ha).2.2.2
    have h1 : a * (a₁ / Nat.gcd a a₁) = a₁ * (a / Nat.gcd a a₁) := by
      have hda : (a / Nat.gcd a a₁) * Nat.gcd a a₁ = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a a₁)
      have hda₁ : (a₁ / Nat.gcd a a₁) * Nat.gcd a a₁ = a₁ := Nat.div_mul_cancel (Nat.gcd_dvd_right a a₁)
      calc a * (a₁ / Nat.gcd a a₁)
          = (a / Nat.gcd a a₁) * Nat.gcd a a₁ * (a₁ / Nat.gcd a a₁) := by rw [hda]
        _ = (a₁ / Nat.gcd a a₁) * Nat.gcd a a₁ * (a / Nat.gcd a a₁) := by ring
        _ = a₁ * (a / Nat.gcd a a₁) := by rw [hda₁]
    have h2 : b * (a₁ / Nat.gcd b a₁) = a₁ * (b / Nat.gcd b a₁) := by
      have hdb : (b / Nat.gcd b a₁) * Nat.gcd b a₁ = b := Nat.div_mul_cancel (Nat.gcd_dvd_left b a₁)
      have hdb₁ : (a₁ / Nat.gcd b a₁) * Nat.gcd b a₁ = a₁ := Nat.div_mul_cancel (Nat.gcd_dvd_right b a₁)
      calc b * (a₁ / Nat.gcd b a₁)
          = (b / Nat.gcd b a₁) * Nat.gcd b a₁ * (a₁ / Nat.gcd b a₁) := by rw [hdb]
        _ = (a₁ / Nat.gcd b a₁) * Nat.gcd b a₁ * (b / Nat.gcd b a₁) := by ring
        _ = a₁ * (b / Nat.gcd b a₁) := by rw [hdb₁]
    have h3 : a * (a₁ / Nat.gcd a a₁) = b * (a₁ / Nat.gcd a a₁) := by
      rw [h1, hu, hv, ← h2]
    exact Nat.eq_of_mul_eq_mul_right hv_pos h3
  -- Bound |A_one| ≤ M
  have hA_one_le : A_one.card ≤ M := by
    rw [← hQ'_card]
    refine Finset.card_le_card_of_injOn (fun a => a / Nat.gcd a a₁) ?_ ?_
    · intro a ha
      exact (hratio_props a (Finset.mem_filter.mp ha).1).1
    · intro a ha b hb hab
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact hratio_inj a ha'.1 b hb'.1 hab (ha'.2.trans hb'.2.symm)
  -- Build directed edge set E₀ ⊆ Fin M × Fin M from A_gt
  let E₀ : Finset (Fin M × Fin M) :=
    (Finset.univ : Finset (Fin M × Fin M)).filter (fun e =>
      ∃ a ∈ A_gt, a / Nat.gcd a a₁ = qVal e.1 ∧ a₁ / Nat.gcd a a₁ = qVal e.2)
  have hA_gt_le_E₀ : A_gt.card ≤ E₀.card := by
    by_cases hgt : A_gt.Nonempty
    · rcases hgt with ⟨a₀, ha₀⟩
      have ha₀' := (Finset.mem_filter.mp ha₀).1
      have hu₀ : a₀ / Nat.gcd a₀ a₁ ∈ Q' := (hratio_props a₀ ha₀').1
      let dflt : Fin M := qIso.symm ⟨a₀ / Nat.gcd a₀ a₁, hu₀⟩
      let g : ℕ → Fin M × Fin M := fun a =>
        if h : a ∈ A_gt then
          let ha' := (Finset.mem_filter.mp h).1
          let huQ' := (hratio_props a ha').1
          let hvQ' : a₁ / Nat.gcd a a₁ ∈ Q' :=
            Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp h).2, (hratio_props a ha').2.1⟩
          (qIso.symm ⟨a / Nat.gcd a a₁, huQ'⟩, qIso.symm ⟨a₁ / Nat.gcd a a₁, hvQ'⟩)
        else (dflt, dflt)
      have hg1 : ∀ a (ha : a ∈ A_gt), qVal (g a).1 = a / Nat.gcd a a₁ := by
        intro a ha
        simp only [g, ha, ↓reduceDIte, qVal, OrderIso.apply_symm_apply]
      have hg2 : ∀ a (ha : a ∈ A_gt), qVal (g a).2 = a₁ / Nat.gcd a a₁ := by
        intro a ha
        simp only [g, ha, ↓reduceDIte, qVal, OrderIso.apply_symm_apply]
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro a ha
        have ha' : a ∈ A_gt := ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, ha', (hg1 a ha').symm, (hg2 a ha').symm⟩⟩
      · intro a ha b hb hab
        have ha' : a ∈ A_gt := ha
        have hb' : b ∈ A_gt := hb
        have h1 : a / Nat.gcd a a₁ = b / Nat.gcd b a₁ := by
          rw [← hg1 a ha', ← hg1 b hb', hab]
        have h2 : a₁ / Nat.gcd a a₁ = a₁ / Nat.gcd b a₁ := by
          rw [← hg2 a ha', ← hg2 b hb', hab]
        exact hratio_inj a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1 h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty.mp hgt]
      simp
  -- Every edge (i, j) ∈ E₀ has j < i
  have hE₀_lt : ∀ i j : Fin M, (i, j) ∈ E₀ → j < i := by
    intro i j hij
    rcases (Finset.mem_filter.mp hij).2 with ⟨a, ha, hu, hv⟩
    have hlt : qVal j < qVal i := by
      rw [← hu, ← hv]
      exact (hratio_props a (Finset.mem_filter.mp ha).1).2.2.1
    exact hqVal_strict.lt_iff_lt.mp hlt
  -- Out-degree function x : ℕ → ℕ
  let outDeg : Fin M → ℕ := fun i => ((Finset.univ : Finset (Fin M)).filter (fun j => (i, j) ∈ E₀)).card
  let x : ℕ → ℕ := fun i => if h : i < M then outDeg ⟨i, h⟩ else 0
  have hE₀_sum : E₀.card = ∑ i ∈ Finset.range M, x i := by
    have h1 : E₀.card = ∑ i : Fin M, outDeg i := by
      have hpart : E₀ = (Finset.univ : Finset (Fin M)).biUnion (fun i =>
          ((Finset.univ : Finset (Fin M)).filter (fun j => (i, j) ∈ E₀)).image (fun j => (i, j))) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, Finset.mem_filter, true_and]
        constructor
        · intro h; exact ⟨i, j, h, rfl⟩
        · rintro ⟨i', j', h', heq⟩
          cases heq
          exact h'
      rw [hpart, Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_image_of_injective]
        intro j₁ j₂ h
        exact (Prod.mk.inj h).2
      · intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hp₂ with ⟨j₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [h1, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i _
    simp [x, i.isLt]
  -- Prove DegIdxCond M x using Lemma 2.1 (2-Path Coprime Multiplication Lemma)
  have hDeg : DegIdxCond M x := by
    intro i hi
    let iF : Fin M := ⟨i, hi⟩
    have hxi : x i = outDeg iF := by simp [x, hi, iF]
    rw [hxi]
    dsimp only [outDeg]
    refine Finset.card_le_card_of_injOn (fun jF : Fin M => jF.val) ?_ ?_
    · intro jF hjF
      have hij : (iF, jF) ∈ E₀ := (Finset.mem_filter.mp hjF).2
      have hji : jF < iF := hE₀_lt iF jF hij
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, ?_⟩
      have hxj : x jF.val = outDeg jF := by simp [x, jF.isLt]
      rw [hxj]
      -- Bound outDeg jF ≤ M - 1 - i via 2-path products qVal iF * qVal k ∈ Q' strictly > qVal iF
      rcases (Finset.mem_filter.mp hij).2 with ⟨aᵣ, haᵣ_gt, huᵣ, hvᵣ⟩
      have haᵣ_mem : aᵣ ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp haᵣ_gt).1
      set S := (Finset.univ : Finset (Fin M)).filter (fun k => (jF, k) ∈ E₀)
      set T := (Finset.univ : Finset (Fin M)).filter (fun t => iF < t)
      have hST : S.card ≤ T.card := by
        -- For every k ∈ S, qVal iF * qVal k ∈ Q' and qVal iF < qVal iF * qVal k
        have hmem_prod : ∀ k ∈ S, qVal iF * qVal k ∈ Q' := by
          intro k hk
          have hjk : (jF, k) ∈ E₀ := (Finset.mem_filter.mp hk).2
          rcases (Finset.mem_filter.mp hjk).2 with ⟨aₛ, haₛ_gt, huₛ, hvₛ⟩
          have haₛ_mem : aₛ ∈ A := Finset.mem_of_mem_erase (Finset.mem_filter.mp haₛ_gt).1
          have hprodQ : qVal iF * qVal k ∈ Q :=
            (erdos539_two_path_mem_cofactorSet hpos ha₁_mem haᵣ_mem haₛ_mem huᵣ hvᵣ huₛ hvₛ).1
          have hge2_i : 2 ≤ qVal iF := hqVal_ge2 iF
          have hge2_k : 2 ≤ qVal k := hqVal_ge2 k
          have hne1 : qVal iF * qVal k ≠ 1 := by nlinarith
          exact Finset.mem_erase.mpr ⟨hne1, hprodQ⟩
        let φ : Fin M → Fin M := fun k =>
          if hk : k ∈ S then qIso.symm ⟨qVal iF * qVal k, hmem_prod k hk⟩ else iF
        have hφ : ∀ k (hk : k ∈ S), qVal (φ k) = qVal iF * qVal k := by
          intro k hk
          simp only [φ, hk, ↓reduceDIte, qVal, OrderIso.apply_symm_apply]
        refine Finset.card_le_card_of_injOn φ ?_ ?_
        · intro k hk
          have hk' : k ∈ S := hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hgt : qVal iF < qVal (φ k) := by
            rw [hφ k hk']
            have hge2_i : 2 ≤ qVal iF := hqVal_ge2 iF
            have hge2_k : 2 ≤ qVal k := hqVal_ge2 k
            nlinarith
          exact hqVal_strict.lt_iff_lt.mp hgt
        · intro k₁ hk₁ k₂ hk₂ heq
          have hk₁' : k₁ ∈ S := hk₁
          have hk₂' : k₂ ∈ S := hk₂
          have hval : qVal iF * qVal k₁ = qVal iF * qVal k₂ := by
            rw [← hφ k₁ hk₁', ← hφ k₂ hk₂', heq]
          have hi_pos : 0 < qVal iF := by have := hqVal_ge2 iF; omega
          have hk_eq : qVal k₁ = qVal k₂ := Nat.eq_of_mul_eq_mul_left hi_pos hval
          exact hqVal_strict.injective hk_eq
      have hT_card : T.card ≤ M - 1 - i := by
        have hsub : T.card ≤ (Finset.Ioo i M).card := by
          refine Finset.card_le_card_of_injOn (fun t : Fin M => t.val) ?_ ?_
          · intro t ht
            have hlt : iF < t := (Finset.mem_filter.mp ht).2
            exact Finset.mem_Ioo.mpr ⟨hlt, t.isLt⟩
          · intro t₁ _ t₂ _ heq
            exact Fin.ext heq
        rw [Nat.card_Ioo] at hsub
        omega
      exact le_trans hST hT_card
    · intro j₁ _ j₂ _ heq
      exact Fin.ext heq
  refine ⟨x, hDeg, ?_⟩
  have hQ_pos : 1 ≤ Q.card := Finset.card_pos.mpr ⟨1, h1Q⟩
  omega

/-- **MAIN END-TO-END THEOREM (`erdos539_full_book_theorem`)**:
For EVERY finite set `A : Finset ℕ` of positive integers (`∀ a ∈ A, 0 < a`),
`4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2`. -/
public theorem erdos539_full_book_theorem (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    4 * A.card ≤ ((cofactorSet A).card + 1) ^ 2 := by
  by_cases hA : A.Nonempty
  · rcases erdos539_degree_index_inequality A hA hpos with ⟨x, hDeg, hcard⟩
    set m := (cofactorSet A).card
    have hm : 1 ≤ m := Finset.card_pos.mpr ⟨1, one_mem_cofactorSet_of_nonempty hA hpos⟩
    have hsum := erdos539_inductive_sum_four_mul_le_sq (m - 1) x hDeg
    have h4 : 4 * A.card ≤ 4 * m + (m - 1) ^ 2 := by omega
    have hsq : 4 * m + (m - 1) ^ 2 = (m + 1) ^ 2 := by
      have hm_eq : m = (m - 1) + 1 := by omega
      nth_rw 1 [hm_eq]
      nth_rw 3 [hm_eq]
      ring
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp

/-- Division form of the Crown Jewel Erdos #539 theorem:
`A.card ≤ ((cofactorSet A).card + 1) ^ 2 / 4`. -/
theorem erdos539_card_le_div_four (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a) :
    A.card ≤ ((cofactorSet A).card + 1) ^ 2 / 4 := by
  have h := erdos539_full_book_theorem A hpos
  omega

/-- Ceiling square-root form of the Crown Jewel Erdos #539 theorem:
for every nonempty `A : Finset ℕ` of positive integers,
`Nat.ceil (2 * Real.sqrt A.card) - 1 ≤ (cofactorSet A).card`. -/
public theorem erdos539_ceil_two_sqrt (A : Finset ℕ) (hpos : ∀ a ∈ A, 0 < a)
    (hcard : 1 ≤ A.card) :
    Nat.ceil (2 * Real.sqrt (A.card : ℝ)) - 1 ≤ (cofactorSet A).card := by
  have h4 := erdos539_full_book_theorem A hpos
  have hreal : (4 : ℝ) * (A.card : ℝ) ≤ (((cofactorSet A).card + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h4
  have hle : 2 * Real.sqrt (A.card : ℝ) ≤ (((cofactorSet A).card + 1 : ℕ) : ℝ) := by
    have hnonneg : 0 ≤ (((cofactorSet A).card + 1 : ℕ) : ℝ) := by positivity
    have hsq : (2 * Real.sqrt (A.card : ℝ)) ^ 2 ≤ (((cofactorSet A).card + 1 : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith [Real.sqrt_nonneg (A.card : ℝ)]
  have hceil : Nat.ceil (2 * Real.sqrt (A.card : ℝ)) ≤ (cofactorSet A).card + 1 :=
    Nat.ceil_le.mpr hle
  omega


end Erdos539
