/-
Copyright (c) 2026 Decoupling formalization.

Prescribed-component AEP lemma (Lemma `sm:lem:component` of the paper).
-/

import QIT.Information.Entropy.RelativeEntropyTraceLog
import QIT.Information.Entropy.Log2Lemmas
import QIT.Util.SDP.HermitianPSDTraceDuality
import QIT.Util.TensorPower
import QIT.States.TraceNorm.Variational
import QIT.States.Schatten
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prescribed-component AEP lemma

This file formalizes the finite-dimensional lemma on the component of a
prescribed marginal used in the rare-preparation converse of
"Decoupling shared quantum states with sublinear entanglement".

For fixed density states `ξ` and `ρ` on a finite-dimensional system and any
rate `a > D(ξ‖ρ)` (with the relative entropy `D` in **bits**, i.e. using
base-two logarithms throughout, matching QIT's `log2` and `State.relativeEntropy`),
there are subnormalized positive operators `Tₙ` on the `n`-fold tensor power
such that

* `0 ≤ Tₙ ≤ 2^{n a} ρ^{⊗n}` in the Loewner order;
* `Tr Tₙ ≤ 1`;
* `‖Tₙ - ξ^{⊗n}‖₁ → 0` in the full Schatten-1 norm.

The support condition is explicit: `Matrix.Supports ξ.matrix ρ.matrix`
(equivalently, `ξ.relativeEntropy ρ ≠ ⊤`).  The construction takes the two
spectral threshold projectors in eigenbases of `ξ` and `ρ`, forms
`Tₙ = Pₙ Qₙ ξ^{⊗n} Qₙ Pₙ`, and controls the acceptance probabilities by a
finite-product Chebyshev estimate for the log-likelihood score.  The
trace-norm convergence is reduced to a purification estimate and contractivity
of the partial trace in the Schatten-1 norm.
-/

open scoped BigOperators Classical ComplexOrder MatrixOrder Topology
open Filter
open QIT

namespace Decoupling.Information

noncomputable section

universe u

private theorem star_eq_of_isHermitian {κ : Type*} {M : CMatrix κ} (hM : M.IsHermitian) :
    star M = M := by
  rw [Matrix.star_eq_conjTranspose]
  exact hM.eq

/-! ## Finite-product laws, log-likelihood scores, and Chebyshev bounds -/

/-- `-log₂ x`, using Lean's convention `log₂ 0 = 0`. -/
def negLog2 (x : ℝ) : ℝ := -log2 x

@[simp]
theorem negLog2_zero : negLog2 0 = 0 := by
  simp [negLog2, log2]

/-- Weight of a length-`n` word under the i.i.d. product law `w`. -/
def seqWeight {α : Type*} [Fintype α] (w : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ :=
  ∏ t : Fin n, w (x t)

/-- Additive single-symbol score along a length-`n` word. -/
def seqScore {α : Type*} [Fintype α] (g : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ :=
  ∑ t : Fin n, g (x t)

theorem seqWeight_nonneg {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ i, 0 ≤ w i)
    (n : ℕ) (x : Fin n → α) : 0 ≤ seqWeight w n x :=
  Finset.prod_nonneg fun t _ => hw (x t)

/-- Product-law weights normalize to one. -/
theorem sum_seqWeight {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∑ i, w i = 1) (n : ℕ) :
    ∑ x : Fin n → α, seqWeight w n x = 1 := by
  unfold seqWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : α) => w i)]
  simp [hw]

/-- Splitting a sum over `Fin (n + 1) → α` into head and tail. -/
theorem sum_fin_succ {α : Type*} [Fintype α] (n : ℕ)
    (F : (Fin (n + 1) → α) → ℝ) :
    ∑ x : Fin (n + 1) → α, F x =
      ∑ a : α, ∑ xs : Fin n → α, F (Fin.cons a xs) := by
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
    Fin.consEquiv (fun _ : Fin (n + 1) => α)
  rw [← Equiv.sum_comp e]
  rw [Fintype.sum_prod_type]
  rfl

theorem seqWeight_cons {α : Type*} [Fintype α] (w : α → ℝ) (n : ℕ)
    (a : α) (xs : Fin n → α) :
    seqWeight w (n + 1) (Fin.cons a xs) = w a * seqWeight w n xs := by
  simp [seqWeight, Fin.prod_univ_succ]

theorem seqScore_cons {α : Type*} [Fintype α] (g : α → ℝ) (n : ℕ)
    (a : α) (xs : Fin n → α) :
    seqScore g (n + 1) (Fin.cons a xs) = g a + seqScore g n xs := by
  simp [seqScore, Fin.sum_univ_succ]

/-- Mean of the additive score under the product law. -/
theorem sum_seqWeight_mul_seqScore {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw : ∑ i, w i = 1) (n : ℕ) :
    ∑ x : Fin n → α, seqWeight w n x * seqScore g n x =
      (n : ℝ) * (∑ i, w i * g i) := by
  induction n with
  | zero => simp [seqWeight, seqScore]
  | succ n ih =>
      rw [sum_fin_succ n]
      have hW : ∑ xs : Fin n → α, seqWeight w n xs = 1 := sum_seqWeight hw n
      calc
        (∑ a : α, ∑ xs : Fin n → α,
            seqWeight w (n + 1) (Fin.cons a xs) *
              seqScore g (n + 1) (Fin.cons a xs))
            = ∑ a : α, ∑ xs : Fin n → α,
                (w a * g a * seqWeight w n xs +
                  w a * (seqWeight w n xs * seqScore g n xs)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun xs _ => ?_
              rw [seqWeight_cons, seqScore_cons]
              ring
        _ = ∑ a : α,
              (w a * g a * (∑ xs : Fin n → α, seqWeight w n xs) +
                w a * (∑ xs : Fin n → α, seqWeight w n xs * seqScore g n xs)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_add_distrib]
              congr 1
              · rw [← Finset.mul_sum]
              · rw [← Finset.mul_sum]
        _ = ∑ a : α, (w a * g a * 1 + w a * ((n : ℝ) * (∑ i, w i * g i))) := by
              rw [hW, ih]
        _ = ((n + 1 : ℕ) : ℝ) * (∑ i, w i * g i) := by
              have hsum : (∑ a : α, (w a * g a * 1 + w a * ((n : ℝ) * (∑ i, w i * g i)))) =
                    (∑ a : α, w a * g a) +
                      (∑ a : α, w a) * ((n : ℝ) * (∑ i, w i * g i)) := by
                calc
                  (∑ a : α, (w a * g a * 1 + w a * ((n : ℝ) * (∑ i, w i * g i))))
                      = (∑ a : α, w a * g a * 1) +
                          ∑ a : α, w a * ((n : ℝ) * (∑ i, w i * g i)) :=
                        Finset.sum_add_distrib
                  _ = (∑ a : α, w a * g a) +
                        (∑ a : α, w a) * ((n : ℝ) * (∑ i, w i * g i)) := by
                        rw [show (∑ a : α, w a) * ((n : ℝ) * (∑ i, w i * g i)) =
                            ∑ a : α, w a * ((n : ℝ) * (∑ i, w i * g i)) from
                            Finset.sum_mul ..]
                        congr 1
                        refine Finset.sum_congr rfl fun a _ => by ring
              rw [hsum, hw]
              simp only [Nat.cast_add, Nat.cast_one]
              ring

/-- Centered score has zero mean. -/
theorem sum_seqWeight_mul_dev {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw : ∑ i, w i = 1) (n : ℕ) :
    ∑ x : Fin n → α, seqWeight w n x *
        (seqScore g n x - (n : ℝ) * (∑ i, w i * g i)) = 0 := by
  have h1 := sum_seqWeight_mul_seqScore (w := w) (g := g) hw n
  have h2 := sum_seqWeight hw n
  calc
    (∑ x : Fin n → α, seqWeight w n x *
        (seqScore g n x - (n : ℝ) * (∑ i, w i * g i)))
        = (∑ x : Fin n → α, seqWeight w n x * seqScore g n x) -
            ((n : ℝ) * (∑ i, w i * g i)) *
              (∑ x : Fin n → α, seqWeight w n x) := by
          have h : (∑ x : Fin n → α, seqWeight w n x *
              (seqScore g n x - (n : ℝ) * (∑ i, w i * g i))) =
              ∑ x : Fin n → α, (seqWeight w n x * seqScore g n x -
                ((n : ℝ) * (∑ i, w i * g i)) * seqWeight w n x) := by
            apply Finset.sum_congr rfl
            intro x _
            ring
          rw [h, Finset.sum_sub_distrib,
            show ((n : ℝ) * (∑ i, w i * g i)) *
                (∑ x : Fin n → α, seqWeight w n x) =
              ∑ x : Fin n → α, ((n : ℝ) * (∑ i, w i * g i)) * seqWeight w n x from
              Finset.mul_sum ..]
    _ = 0 := by rw [h1, h2]; ring

/-- Variance of the additive score under the i.i.d. product law is linear in `n`. -/
theorem sum_seqWeight_mul_dev_sq {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw : ∑ i, w i = 1) (n : ℕ) :
    ∑ x : Fin n → α, seqWeight w n x *
        (seqScore g n x - (n : ℝ) * (∑ i, w i * g i)) ^ 2 =
      (n : ℝ) * (∑ i, w i * (g i - ∑ i, w i * g i) ^ 2) := by
  induction n with
  | zero => simp [seqWeight, seqScore]
  | succ n ih =>
      set m : ℝ := ∑ i, w i * g i
      set v : ℝ := ∑ i, w i * (g i - m) ^ 2
      have hW : ∑ xs : Fin n → α, seqWeight w n xs = 1 := sum_seqWeight hw n
      have hdev : ∑ xs : Fin n → α, seqWeight w n xs *
          (seqScore g n xs - (n : ℝ) * m) = 0 :=
        sum_seqWeight_mul_dev (w := w) (g := g) hw n
      have hsingle : ∑ a : α, w a * (g a - m) = 0 := by
        have hw' : ∑ a : α, w a * g a = m := rfl
        calc
          (∑ a : α, w a * (g a - m))
              = (∑ a : α, w a * g a) - m * (∑ a : α, w a) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro a _
                ring
          _ = 0 := by rw [hw', hw]; ring
      calc
        (∑ x : Fin (n + 1) → α, seqWeight w (n + 1) x *
            (seqScore g (n + 1) x - ((n + 1 : ℕ) : ℝ) * m) ^ 2)
            = ∑ a : α, ∑ xs : Fin n → α,
                seqWeight w n xs * w a *
                  ((g a - m) + (seqScore g n xs - (n : ℝ) * m)) ^ 2 := by
              rw [sum_fin_succ n]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun xs _ => ?_
              rw [seqWeight_cons, seqScore_cons]
              push_cast
              ring_nf
        _ = ∑ a : α, ∑ xs : Fin n → α,
              (w a * seqWeight w n xs * (g a - m) ^ 2 +
                2 * (w a * (g a - m)) * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) +
                w a * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2)) := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun xs _ => ?_
              ring
        _ = v * 1 +
              2 * (∑ a : α, w a * (g a - m)) *
                (∑ xs : Fin n → α, seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) +
              1 * ((n : ℝ) * v) := by
              have hsplit : (∑ a : α, ∑ xs : Fin n → α,
                  (w a * seqWeight w n xs * (g a - m) ^ 2 +
                    2 * (w a * (g a - m)) *
                      (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) +
                    w a * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2))) =
                  (∑ a : α, ∑ xs : Fin n → α,
                      w a * seqWeight w n xs * (g a - m) ^ 2) +
                    (∑ a : α, ∑ xs : Fin n → α,
                      2 * (w a * (g a - m)) *
                        (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m))) +
                    (∑ a : α, ∑ xs : Fin n → α,
                      w a * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2)) := by
                simp only [Finset.sum_add_distrib]
              have hT1 : (∑ a : α, ∑ xs : Fin n → α,
                    w a * seqWeight w n xs * (g a - m) ^ 2) = v * 1 := by
                calc
                  (∑ a : α, ∑ xs : Fin n → α,
                      w a * seqWeight w n xs * (g a - m) ^ 2)
                      = ∑ a : α, ∑ xs : Fin n → α,
                          (w a * (g a - m) ^ 2) * seqWeight w n xs := by
                        apply Finset.sum_congr rfl; intro a _
                        apply Finset.sum_congr rfl; intro xs _
                        ring
                  _ = (∑ a : α, w a * (g a - m) ^ 2) *
                        (∑ xs : Fin n → α, seqWeight w n xs) := by
                        rw [← Finset.sum_mul_sum]
                  _ = v * 1 := by rw [hW]
              have hT2 : (∑ a : α, ∑ xs : Fin n → α,
                    2 * (w a * (g a - m)) *
                      (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m))) =
                    2 * (∑ a : α, w a * (g a - m)) *
                      (∑ xs : Fin n → α,
                        seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) := by
                calc
                  (∑ a : α, ∑ xs : Fin n → α,
                      2 * (w a * (g a - m)) *
                        (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)))
                      = (∑ a : α, 2 * (w a * (g a - m))) *
                          (∑ xs : Fin n → α,
                            seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) := by
                        rw [← Finset.sum_mul_sum]
                  _ = 2 * (∑ a : α, w a * (g a - m)) *
                        (∑ xs : Fin n → α,
                          seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m)) := by
                        have hmul : 2 * (∑ a : α, w a * (g a - m)) =
                            ∑ a : α, 2 * (w a * (g a - m)) := by
                          rw [Finset.mul_sum]
                        rw [hmul]
              have hT3 : (∑ a : α, ∑ xs : Fin n → α,
                    w a * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2)) =
                    1 * ((n : ℝ) * v) := by
                calc
                  (∑ a : α, ∑ xs : Fin n → α,
                      w a * (seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2))
                      = (∑ a : α, w a) *
                          (∑ xs : Fin n → α,
                            seqWeight w n xs * (seqScore g n xs - (n : ℝ) * m) ^ 2) := by
                        rw [← Finset.sum_mul_sum]
                  _ = 1 * ((n : ℝ) * v) := by rw [hw, ih]
              rw [hsplit, hT1, hT2, hT3]
        _ = ((n + 1 : ℕ) : ℝ) * v := by
              rw [hsingle, hdev]
              simp only [Nat.cast_add, Nat.cast_one]
              ring

/-- Finite Chebyshev inequality for the additive score under the product law. -/
theorem seqWeight_dev_tail_le {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ x : Fin n → α,
        seqWeight w n x *
          (if t ≤ |seqScore g n x - (n : ℝ) * (∑ i, w i * g i)| then 1 else 0) ≤
      ((n : ℝ) * (∑ i, w i * (g i - ∑ i, w i * g i) ^ 2)) / t ^ 2 := by
  set m : ℝ := ∑ i, w i * g i
  set v : ℝ := ∑ i, w i * (g i - m) ^ 2
  have hdev := sum_seqWeight_mul_dev_sq (w := w) (g := g) hw n
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  rw [le_div_iff₀ ht2, mul_comm]
  calc
    (t ^ 2) * (∑ x : Fin n → α,
        seqWeight w n x *
          (if t ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0))
        = ∑ x : Fin n → α,
            seqWeight w n x *
              (if t ≤ |seqScore g n x - (n : ℝ) * m| then t ^ 2 else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          split_ifs <;> ring
    _ ≤ ∑ x : Fin n → α,
          seqWeight w n x * (seqScore g n x - (n : ℝ) * m) ^ 2 := by
          apply Finset.sum_le_sum
          intro x _
          apply mul_le_mul_of_nonneg_left _ (seqWeight_nonneg hw0 n x)
          split_ifs with h
          · have hsq : t ^ 2 ≤ |seqScore g n x - (n : ℝ) * m| ^ 2 :=
              pow_le_pow_left₀ ht.le h 2
            simpa [sq_abs] using hsq
          · exact sq_nonneg _
    _ = (n : ℝ) * v := hdev

/-- Lower one-sided Chebyshev tail bound. -/
theorem seqWeight_dev_lower_le {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x : Fin n → α,
        (if seqScore g n x ≤ (n : ℝ) * ((∑ i, w i * g i) - δ)
          then seqWeight w n x else 0) ≤
      (∑ i, w i * (g i - ∑ i, w i * g i) ^ 2) / ((n : ℝ) * δ ^ 2) := by
  set m : ℝ := ∑ i, w i * g i
  set v : ℝ := ∑ i, w i * (g i - m) ^ 2
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) * δ := mul_pos hnR hδ
  have hcheb := seqWeight_dev_tail_le (w := w) (g := g) hw0 hw n ht
  have hle : ∀ x : Fin n → α,
      (if seqScore g n x ≤ (n : ℝ) * (m - δ) then seqWeight w n x else 0) ≤
        seqWeight w n x *
          (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) := by
    intro x
    by_cases h : seqScore g n x ≤ (n : ℝ) * (m - δ)
    · have hdev : (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| := by
        have h1 : (n : ℝ) * δ ≤ (n : ℝ) * m - seqScore g n x := by
          have := mul_le_mul_of_nonneg_left h hnR.le
          nlinarith
        have h2 : (n : ℝ) * m - seqScore g n x = -(seqScore g n x - (n : ℝ) * m) := by ring
        rw [h2] at h1
        exact h1.trans (neg_le_abs _)
      simp [h, hdev]
    · have hnn : 0 ≤ seqWeight w n x *
          (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) := by
        apply mul_nonneg (seqWeight_nonneg hw0 n x)
        split_ifs <;> simp
      simpa [h] using hnn
  calc
    (∑ x : Fin n → α,
        (if seqScore g n x ≤ (n : ℝ) * (m - δ) then seqWeight w n x else 0))
        ≤ ∑ x : Fin n → α, seqWeight w n x *
            (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) :=
          Finset.sum_le_sum fun x _ => hle x
    _ ≤ ((n : ℝ) * v) / ((n : ℝ) * δ) ^ 2 := hcheb
    _ = v / ((n : ℝ) * δ ^ 2) := by
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          have hδ0 : δ ≠ 0 := hδ.ne'
          field_simp [hn0, hδ0]

/-- Upper one-sided Chebyshev tail bound. -/
theorem seqWeight_dev_upper_le {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∑ x : Fin n → α,
        (if (n : ℝ) * ((∑ i, w i * g i) + δ) ≤ seqScore g n x
          then seqWeight w n x else 0) ≤
      (∑ i, w i * (g i - ∑ i, w i * g i) ^ 2) / ((n : ℝ) * δ ^ 2) := by
  set m : ℝ := ∑ i, w i * g i
  set v : ℝ := ∑ i, w i * (g i - m) ^ 2
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have ht : 0 < (n : ℝ) * δ := mul_pos hnR hδ
  have hcheb := seqWeight_dev_tail_le (w := w) (g := g) hw0 hw n ht
  have hle : ∀ x : Fin n → α,
      (if (n : ℝ) * (m + δ) ≤ seqScore g n x then seqWeight w n x else 0) ≤
        seqWeight w n x *
          (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) := by
    intro x
    by_cases h : (n : ℝ) * (m + δ) ≤ seqScore g n x
    · have hdev : (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| := by
        have h1 : (n : ℝ) * δ ≤ seqScore g n x - (n : ℝ) * m := by
          have := mul_le_mul_of_nonneg_left h hnR.le
          nlinarith
        exact h1.trans (le_abs_self _)
      simp [h, hdev]
    · have hnn : 0 ≤ seqWeight w n x *
          (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) := by
        apply mul_nonneg (seqWeight_nonneg hw0 n x)
        split_ifs <;> simp
      simpa [h] using hnn
  calc
    (∑ x : Fin n → α,
        (if (n : ℝ) * (m + δ) ≤ seqScore g n x then seqWeight w n x else 0))
        ≤ ∑ x : Fin n → α, seqWeight w n x *
            (if (n : ℝ) * δ ≤ |seqScore g n x - (n : ℝ) * m| then 1 else 0) :=
          Finset.sum_le_sum fun x _ => hle x
    _ ≤ ((n : ℝ) * v) / ((n : ℝ) * δ) ^ 2 := hcheb
    _ = v / ((n : ℝ) * δ ^ 2) := by
          have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
          have hδ0 : δ ≠ 0 := hδ.ne'
          field_simp [hn0, hδ0]

/-- The variance `∑ wᵢ (gᵢ - m)²` is nonnegative under any probability weight. -/
theorem seqVariance_nonneg {α : Type*} [Fintype α] {w g : α → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (m : ℝ) : 0 ≤ ∑ i : α, w i * (g i - m) ^ 2 :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw0 i) (sq_nonneg _)

/-- A real sequence bounded by `C / (n δ²)` tends to zero. -/
theorem tendsto_const_div_nat_mul_sq {C δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => C / ((n : ℝ) * δ ^ 2)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hmul : Tendsto (fun n : ℕ => (C / δ ^ 2) * ((n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (C / δ ^ 2)
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hδ0 : δ ^ 2 ≠ 0 := by positivity
  field_simp

/-- Lower-tail rejection probability tends to zero. -/
theorem tendsto_seqWeight_dev_lower_zero {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      ∑ x : Fin n → α,
        (if seqScore g n x ≤ (n : ℝ) * ((∑ i, w i * g i) - δ)
          then seqWeight w n x else 0)) atTop (𝓝 0) := by
  set v : ℝ := ∑ i, w i * (g i - ∑ i, w i * g i) ^ 2
  have hlim := tendsto_const_div_nat_mul_sq (C := v) hδ
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n =>
      Finset.sum_nonneg fun x _ => by
        split_ifs <;> simp [seqWeight_nonneg hw0 n x]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact seqWeight_dev_lower_le hw0 hw (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hδ

/-- Upper-tail rejection probability tends to zero. -/
theorem tendsto_seqWeight_dev_upper_zero {α : Type*} [Fintype α] {w g : α → ℝ}
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      ∑ x : Fin n → α,
        (if (n : ℝ) * ((∑ i, w i * g i) + δ) ≤ seqScore g n x
          then seqWeight w n x else 0)) atTop (𝓝 0) := by
  set v : ℝ := ∑ i, w i * (g i - ∑ i, w i * g i) ^ 2
  have hlim := tendsto_const_div_nat_mul_sq (C := v) hδ
  refine squeeze_zero' ?_ ?_ hlim
  · exact Eventually.of_forall fun n =>
      Finset.sum_nonneg fun x _ => by
        split_ifs <;> simp [seqWeight_nonneg hw0 n x]
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    exact seqWeight_dev_upper_le hw0 hw (Nat.lt_of_lt_of_le Nat.zero_lt_one hn) hδ

/-! ## Entrywise tensor powers and spectral mask projectors -/

section MatrixLayer

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Entrywise tensor power of a matrix on the word type `Fin n → α`. -/
def entryTensorPow (M : CMatrix α) (n : ℕ) : CMatrix (Fin n → α) :=
  QIT.TensorPower.tensorPowMatrixPi M n

omit [Fintype α] [DecidableEq α] in
@[simp]
theorem entryTensorPow_apply (M : CMatrix α) (n : ℕ) (x y : Fin n → α) :
    entryTensorPow M n x y = ∏ t : Fin n, M (x t) (y t) := rfl

omit [DecidableEq α] in
theorem entryTensorPow_mul (M N : CMatrix α) (n : ℕ) :
    entryTensorPow (M * N) n = entryTensorPow M n * entryTensorPow N n :=
  QIT.TensorPower.tensorPowMatrixPi_mul M N n

omit [Fintype α] in
@[simp]
theorem entryTensorPow_one (n : ℕ) :
    entryTensorPow (1 : CMatrix α) n = 1 :=
  QIT.TensorPower.tensorPowMatrixPi_one n

private lemma star_prod_fin : ∀ (n : ℕ) (f : Fin n → ℂ),
    star (∏ t : Fin n, f t) = ∏ t : Fin n, star (f t)
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, star_mul,
        star_prod_fin n (fun t => f t.succ), mul_comm]

omit [Fintype α] [DecidableEq α] in
theorem entryTensorPow_star (M : CMatrix α) (n : ℕ) :
    entryTensorPow (star M) n = star (entryTensorPow M n) := by
  ext x y
  simp only [entryTensorPow_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  exact (star_prod_fin n (fun t : Fin n => M (y t) (x t))).symm

omit [Fintype α] in
theorem entryTensorPow_diagonal (d : α → ℝ) (n : ℕ) :
    entryTensorPow (Matrix.diagonal (fun i => (d i : ℂ))) n =
      Matrix.diagonal (fun x : Fin n → α =>
        ((∏ t : Fin n, d (x t) : ℝ) : ℂ)) := by
  classical
  ext x y
  simp only [entryTensorPow_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    exact (RCLike.ofReal_prod Finset.univ (fun t : Fin n => d (x t))).symm
  · have hne : ∃ t : Fin n, x t ≠ y t := Function.ne_iff.mp hxy
    obtain ⟨t, ht⟩ := hne
    rw [ite_eq_right hxy]
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht])

theorem entryTensorPow_mul_star {M : CMatrix α} (hM : M * star M = 1) (n : ℕ) :
    entryTensorPow M n * star (entryTensorPow M n) = 1 := by
  rw [← entryTensorPow_star, ← entryTensorPow_mul, hM, entryTensorPow_one]

theorem entryTensorPow_star_mul {M : CMatrix α} (hM : star M * M = 1) (n : ℕ) :
    star (entryTensorPow M n) * entryTensorPow M n = 1 := by
  rw [← entryTensorPow_star, ← entryTensorPow_mul, hM, entryTensorPow_one]

/-- Diagonal matrix with `1` on a decidable predicate and `0` elsewhere. -/
def diagIndicator (p : α → Prop) [DecidablePred p] : CMatrix α :=
  Matrix.diagonal (fun i => if p i then (1 : ℂ) else (0 : ℂ))

theorem diagIndicator_mul_self (p : α → Prop) [DecidablePred p] :
    diagIndicator p * diagIndicator p = diagIndicator p := by
  unfold diagIndicator
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hp : p i <;> simp [hp]

omit [Fintype α] in
theorem diagIndicator_star (p : α → Prop) [DecidablePred p] :
    star (diagIndicator p) = diagIndicator p := by
  unfold diagIndicator
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  by_cases hp : p i <;> simp [hp]

omit [Fintype α] in
theorem diagIndicator_add_compl (p : α → Prop) [DecidablePred p] :
    diagIndicator p + diagIndicator (fun i => ¬ p i) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hp : p i <;> simp [diagIndicator, hp]
  · simp [diagIndicator, hij]

/-- Conjugated diagonal indicator matrix `W diag(1_p) W*`. -/
def maskMatrix (W : CMatrix α) (p : α → Prop) [DecidablePred p] : CMatrix α :=
  W * diagIndicator p * star W

theorem maskMatrix_eq_mul_conjTranspose (W : CMatrix α) (p : α → Prop) [DecidablePred p] :
    maskMatrix W p = (W * diagIndicator p) * star (W * diagIndicator p) := by
  unfold maskMatrix
  rw [StarMul.star_mul, diagIndicator_star]
  rw [← Matrix.mul_assoc (W * diagIndicator p) (diagIndicator p) (star W)]
  rw [Matrix.mul_assoc W (diagIndicator p) (diagIndicator p), diagIndicator_mul_self]

theorem maskMatrix_posSemidef (W : CMatrix α) (p : α → Prop) [DecidablePred p] :
    (maskMatrix W p).PosSemidef := by
  rw [maskMatrix_eq_mul_conjTranspose, Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_self_mul_conjTranspose (W * diagIndicator p)

theorem maskMatrix_isHermitian (W : CMatrix α) (p : α → Prop) [DecidablePred p] :
    (maskMatrix W p).IsHermitian :=
  (maskMatrix_posSemidef W p).1

theorem maskMatrix_idempotent (W : CMatrix α) (p : α → Prop) [DecidablePred p]
    (hW : star W * W = 1) :
    maskMatrix W p * maskMatrix W p = maskMatrix W p := by
  unfold maskMatrix
  calc
    (W * diagIndicator p * star W) * (W * diagIndicator p * star W)
        = W * diagIndicator p * (star W * W) * diagIndicator p * star W := by
            noncomm_ring
    _ = W * diagIndicator p * 1 * diagIndicator p * star W := by rw [hW]
    _ = W * diagIndicator p * star W := by
          rw [Matrix.mul_one, Matrix.mul_assoc W (diagIndicator p) (diagIndicator p),
            diagIndicator_mul_self]

theorem maskMatrix_add_compl (W : CMatrix α) (p : α → Prop) [DecidablePred p]
    (hW : W * star W = 1) :
    maskMatrix W p + maskMatrix W (fun i => ¬ p i) = 1 := by
  unfold maskMatrix
  have hD := diagIndicator_add_compl p
  calc
    W * diagIndicator p * star W + W * diagIndicator (fun i => ¬ p i) * star W
        = W * (diagIndicator p + diagIndicator (fun i => ¬ p i)) * star W := by
            noncomm_ring
    _ = W * 1 * star W := by rw [hD]
    _ = 1 := by rw [Matrix.mul_one, hW]

theorem maskMatrix_le_one (W : CMatrix α) (p : α → Prop) [DecidablePred p]
    (hW : W * star W = 1) : maskMatrix W p ≤ 1 := by
  rw [Matrix.le_iff]
  have hsum := maskMatrix_add_compl W p hW
  have hsub : 1 - maskMatrix W p = maskMatrix W (fun i => ¬ p i) := by
    rw [← hsum]
    abel
  rw [hsub]
  exact maskMatrix_posSemidef W (fun i => ¬ p i)

theorem trace_conj_real_diagonal_re (W : CMatrix α) (hW : star W * W = 1)
    (d : α → ℝ) :
    ((W * Matrix.diagonal (fun i => (d i : ℂ)) * star W).trace).re =
      ∑ i : α, d i := by
  calc
    ((W * Matrix.diagonal (fun i => (d i : ℂ)) * star W).trace).re
        = ((star W * W * Matrix.diagonal (fun i => (d i : ℂ))).trace).re := by
          rw [Matrix.trace_mul_cycle W (Matrix.diagonal (fun i => (d i : ℂ))) (star W)]
    _ = ((Matrix.diagonal (fun i => (d i : ℂ))).trace).re := by
          rw [hW, Matrix.one_mul]
    _ = ∑ i : α, d i := by
          rw [Matrix.trace_diagonal, Complex.re_sum]
          exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

theorem trace_conj_diag_mul_conj_diag_re (W₁ W₂ : CMatrix α)
    (d₁ d₂ : α → ℝ) :
    (((W₁ * Matrix.diagonal (fun i => (d₁ i : ℂ)) * star W₁) *
      (W₂ * Matrix.diagonal (fun i => (d₂ i : ℂ)) * star W₂)).trace).re =
      ∑ i : α, ∑ j : α,
        d₁ i * d₂ j * Complex.normSq ((star W₁ * W₂) i j) := by
  let D₁ : CMatrix α := Matrix.diagonal (fun i => (d₁ i : ℂ))
  let D₂ : CMatrix α := Matrix.diagonal (fun i => (d₂ i : ℂ))
  let A : CMatrix α := star W₁ * W₂
  have hAstar : star A = star W₂ * W₁ := by
    simp [A, star_mul]
  have htrace : (((W₁ * D₁ * star W₁) * (W₂ * D₂ * star W₂)).trace) =
      (D₁ * A * D₂ * star A).trace := by
    have h1 : (W₁ * D₁ * star W₁) * (W₂ * D₂ * star W₂) =
        W₁ * (D₁ * A * D₂ * star W₂) := by
      simp only [A]
      noncomm_ring
    rw [h1, Matrix.trace_mul_comm W₁ (D₁ * A * D₂ * star W₂)]
    have h2 : (D₁ * A * D₂ * star W₂) * W₁ = D₁ * A * D₂ * star A := by
      rw [Matrix.mul_assoc (D₁ * A * D₂) (star W₂) W₁, ← hAstar]
    rw [h2]
  have hleft : ∀ i j : α, (D₁ * A * D₂) i j =
      (d₁ i : ℂ) * A i j * (d₂ j : ℂ) := by
    intro i j
    simp only [D₁, D₂, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have htrace2 : (D₁ * A * D₂ * star A).trace =
      ∑ i : α, ∑ k : α,
        (d₁ i : ℂ) * A i k * (d₂ k : ℂ) * star (A i k) := by
    rw [Matrix.trace]
    simp only [Matrix.diag]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [hleft i k]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  have hreal : (((D₁ * A * D₂ * star A).trace).re) =
      ∑ i : α, ∑ k : α, d₁ i * d₂ k * Complex.normSq (A i k) := by
    rw [htrace2, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro k _
    have hnorm : ((A i k * star (A i k)).re) = Complex.normSq (A i k) := by
      have hc := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := A i k))
      simpa [Complex.ofReal_re, mul_comm] using hc.symm
    have hterm :
        ((d₁ i : ℂ) * A i k * (d₂ k : ℂ) * star (A i k)) =
          ((d₁ i * d₂ k : ℝ) : ℂ) * (A i k * star (A i k)) := by
      push_cast
      ring
    rw [hterm, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hnorm]
  rw [htrace, hreal]

theorem conj_diagonal_nonneg_posSemidef (W : CMatrix α) (s : α → ℝ)
    (hs : ∀ i, 0 ≤ s i) :
    (W * Matrix.diagonal (fun i => (s i : ℂ)) * star W).PosSemidef := by
  let E : CMatrix α := Matrix.diagonal (fun i => ((Real.sqrt (s i) : ℝ) : ℂ))
  have hE : (W * E) * star (W * E) =
      W * Matrix.diagonal (fun i => (s i : ℂ)) * star W := by
    have hEself : star E = E := by
      unfold E
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp
    have hEE : E * E = Matrix.diagonal (fun i => (s i : ℂ)) := by
      unfold E
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hs i)]
    calc
      (W * E) * star (W * E) = (W * E) * (star E * star W) := by rw [StarMul.star_mul]
      _ = W * (E * E) * star W := by rw [hEself]; noncomm_ring
      _ = W * Matrix.diagonal (fun i => (s i : ℂ)) * star W := by rw [hEE]
  have hpsd := Matrix.posSemidef_self_mul_conjTranspose (W * E)
  rw [← Matrix.star_eq_conjTranspose] at hpsd
  rwa [hE] at hpsd

theorem maskMatrix_mul_diagConj_mul_maskMatrix_eq
    (W : CMatrix α) (hWl : star W * W = 1)
    (p : α → Prop) [DecidablePred p] (d : α → ℝ) :
    maskMatrix W p * (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W) *
        maskMatrix W p =
      W * Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) * star W := by
  let Dp : CMatrix α := diagIndicator p
  let Dd : CMatrix α := Matrix.diagonal (fun i => (d i : ℂ))
  have hdiag : Dp * Dd * Dp =
      Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) := by
    unfold Dp diagIndicator
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hp : p i <;> simp [hp]
  unfold maskMatrix
  change (W * Dp * star W) * (W * Dd * star W) * (W * Dp * star W) = _
  calc
    (W * Dp * star W) * (W * Dd * star W) * (W * Dp * star W)
        = W * Dp * (star W * W) * Dd * (star W * W) * Dp * star W := by
            noncomm_ring
    _ = W * Dp * 1 * Dd * 1 * Dp * star W := by rw [hWl]
    _ = W * Dp * Dd * Dp * star W := by
          rw [Matrix.mul_one, Matrix.mul_one]
    _ = W * (Dp * Dd * Dp) * star W := by noncomm_ring
    _ = W * Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) * star W := by rw [hdiag]

theorem maskMatrix_mul_diagConj_mul_maskMatrix_le
    (W : CMatrix α) (hWl : star W * W = 1) (p : α → Prop) [DecidablePred p]
    (d : α → ℝ) (c : ℝ) (hp : ∀ i, p i → d i ≤ c) :
    maskMatrix W p * (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W) *
        maskMatrix W p ≤ ((c : ℝ) : ℂ) • maskMatrix W p := by
  rw [Matrix.le_iff]
  rw [maskMatrix_mul_diagConj_mul_maskMatrix_eq W hWl p d]
  have hsmul : ((c : ℝ) : ℂ) • maskMatrix W p =
      W * Matrix.diagonal (fun i => ((if p i then c else 0 : ℝ) : ℂ)) * star W := by
    unfold maskMatrix diagIndicator
    calc
      ((c : ℝ) : ℂ) • (W * Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) * star W)
          = (((c : ℝ) : ℂ) • (W * Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0))) *
              star W := by rw [Matrix.smul_mul]
      _ = (W * (((c : ℝ) : ℂ) •
              Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0))) * star W := by
            rw [Matrix.mul_smul]
      _ = W * Matrix.diagonal (fun i => ((if p i then c else 0 : ℝ) : ℂ)) * star W := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              by_cases hpi : p i <;> simp [hpi]
            · simp [hij]
  have hdiffdiag :
      Matrix.diagonal (fun i => ((if p i then c else 0 : ℝ) : ℂ)) -
        Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) =
      Matrix.diagonal (fun i => ((if p i then c - d i else 0 : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hpi : p i <;> simp [hpi]
    · simp [hij]
  have hdiff :
      ((c : ℝ) : ℂ) • maskMatrix W p -
        W * Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) * star W =
      W * Matrix.diagonal (fun i => ((if p i then c - d i else 0 : ℝ) : ℂ)) * star W := by
    rw [hsmul]
    calc
      W * Matrix.diagonal (fun i => ((if p i then c else 0 : ℝ) : ℂ)) * star W -
          W * Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0) * star W
          = W * (Matrix.diagonal (fun i => ((if p i then c else 0 : ℝ) : ℂ)) -
              Matrix.diagonal (fun i => if p i then (d i : ℂ) else 0)) * star W := by
                noncomm_ring
      _ = W * Matrix.diagonal (fun i => ((if p i then c - d i else 0 : ℝ) : ℂ)) * star W := by
                rw [hdiffdiag]
  rw [hdiff]
  apply conj_diagonal_nonneg_posSemidef
  intro i
  by_cases hpi : p i
  · simp [hpi, sub_nonneg.mpr (hp i hpi)]
  · simp [hpi]

theorem maskMatrix_le_inv_mul_diagConj
    (W : CMatrix α) (p : α → Prop) [DecidablePred p] (d : α → ℝ) (t : ℝ)
    (ht : 0 < t) (hd0 : ∀ i, 0 ≤ d i) (hp : ∀ i, p i → t ≤ d i) :
    maskMatrix W p ≤ ((t⁻¹ : ℝ) : ℂ) •
      (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W) := by
  rw [Matrix.le_iff]
  have hsmul : ((t⁻¹ : ℝ) : ℂ) •
      (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W) =
      W * Matrix.diagonal (fun i => ((t⁻¹ * d i : ℝ) : ℂ)) * star W := by
    calc
      ((t⁻¹ : ℝ) : ℂ) • (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W)
          = (((t⁻¹ : ℝ) : ℂ) • (W * Matrix.diagonal (fun i => (d i : ℂ)))) * star W := by
            rw [Matrix.smul_mul]
      _ = (W * (((t⁻¹ : ℝ) : ℂ) • Matrix.diagonal (fun i => (d i : ℂ)))) * star W := by
            rw [Matrix.mul_smul]
      _ = W * Matrix.diagonal (fun i => ((t⁻¹ * d i : ℝ) : ℂ)) * star W := by
            congr 2
            ext i j
            by_cases hij : i = j
            · subst hij
              simp
            · simp [hij]
  have hdiff :
      ((t⁻¹ : ℝ) : ℂ) • (W * Matrix.diagonal (fun i => (d i : ℂ)) * star W) -
        maskMatrix W p =
      W * Matrix.diagonal (fun i => ((t⁻¹ * d i - if p i then 1 else 0 : ℝ) : ℂ)) * star W := by
    rw [hsmul]
    unfold maskMatrix diagIndicator
    have hdiag :
        Matrix.diagonal (fun i => ((t⁻¹ * d i : ℝ) : ℂ)) -
          Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) =
        Matrix.diagonal (fun i => ((t⁻¹ * d i - if p i then 1 else 0 : ℝ) : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hpi : p i <;> simp [hpi]
      · simp [hij]
    calc
      W * Matrix.diagonal (fun i => ((t⁻¹ * d i : ℝ) : ℂ)) * star W -
          W * Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0) * star W
          = W * (Matrix.diagonal (fun i => ((t⁻¹ * d i : ℝ) : ℂ)) -
              Matrix.diagonal (fun i => if p i then (1 : ℂ) else 0)) * star W := by
                noncomm_ring
      _ = W * Matrix.diagonal (fun i => ((t⁻¹ * d i - if p i then 1 else 0 : ℝ) : ℂ)) *
            star W := by rw [hdiag]
  rw [hdiff]
  apply conj_diagonal_nonneg_posSemidef
  intro i
  have htinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  by_cases hpi : p i
  · simp only [hpi, ↓reduceIte]
    have h1 : 1 ≤ t⁻¹ * d i := by
      calc (1 : ℝ) = t⁻¹ * t := by field_simp
        _ ≤ t⁻¹ * d i := mul_le_mul_of_nonneg_left (hp i hpi) htinv
    linarith
  · simp only [hpi, ↓reduceIte, sub_zero]
    exact mul_nonneg htinv (hd0 i)

theorem sandwich_mono {P A B : CMatrix α} (hPherm : P.IsHermitian) (hAB : A ≤ B) :
    P * A * P ≤ P * B * P := by
  rw [Matrix.le_iff] at hAB ⊢
  have hconj : (P * (B - A) * star P).PosSemidef := hAB.mul_mul_conjTranspose_same P
  rw [star_eq_of_isHermitian hPherm] at hconj
  have heq : P * B * P - P * A * P = P * (B - A) * P := by noncomm_ring
  rwa [heq]

theorem sandwich_le_one_mul {P Q : CMatrix α} (hPherm : P.IsHermitian) (hQle : Q ≤ 1) :
    P * Q * P ≤ P * 1 * P := by
  rw [Matrix.le_iff] at hQle ⊢
  have hconj : (P * (1 - Q) * star P).PosSemidef :=
    hQle.mul_mul_conjTranspose_same P
  rw [star_eq_of_isHermitian hPherm] at hconj
  have heq : P * 1 * P - P * Q * P = P * (1 - Q) * P := by noncomm_ring
  rwa [heq]

omit [Fintype α] [DecidableEq α] in
theorem scalar_smul_le_smul_of_posSemidef {M : CMatrix α} (hM : M.PosSemidef)
    {c d : ℝ} (hcd : c ≤ d) :
    ((c : ℝ) : ℂ) • M ≤ ((d : ℝ) : ℂ) • M := by
  rw [Matrix.le_iff]
  have hdiff : ((d : ℝ) : ℂ) • M - ((c : ℝ) : ℂ) • M =
      (((d - c : ℝ) : ℂ)) • M := by
    ext i j
    simp [Matrix.smul_apply, Complex.real_smul]
    ring
  rw [hdiff]
  apply Matrix.PosSemidef.smul hM
  exact_mod_cast sub_nonneg.mpr hcd

end MatrixLayer

/-! ## Amplitude norms, projections, and target-side application -/

section AmplitudeLayer

variable {κ : Type u} [Fintype κ]

/-- Squared Euclidean norm of a finite complex amplitude vector. -/
def ampNormSq (v : κ → ℂ) : ℝ :=
  ∑ i : κ, Complex.normSq (v i)

/-- Euclidean norm of a finite complex amplitude vector. -/
def ampNorm (v : κ → ℂ) : ℝ :=
  Real.sqrt (ampNormSq v)

theorem ampNormSq_nonneg (v : κ → ℂ) : 0 ≤ ampNormSq v :=
  Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem ampNorm_nonneg (v : κ → ℂ) : 0 ≤ ampNorm v :=
  Real.sqrt_nonneg _

theorem ampNormSq_eq_norm_sq (v : κ → ℂ) :
    ampNormSq v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ ^ 2 := by
  have h : ampNormSq v = ∑ i : κ, ‖v i‖ ^ 2 := by
    unfold ampNormSq
    apply Finset.sum_congr rfl
    intro i _
    exact Complex.normSq_eq_norm_sq (v i)
  rw [h]
  simpa using (PiLp.norm_sq_eq_of_L2 (fun _ : κ => ℂ) (WithLp.toLp 2 v)).symm

theorem ampNorm_eq_norm (v : κ → ℂ) :
    ampNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ κ)‖ := by
  rw [ampNorm, ampNormSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

theorem ampNorm_add_le (v w : κ → ℂ) :
    ampNorm (v + w) ≤ ampNorm v + ampNorm w := by
  rw [ampNorm_eq_norm, ampNorm_eq_norm, ampNorm_eq_norm]
  have h : (WithLp.toLp 2 (v + w) : EuclideanSpace ℂ κ) =
      (WithLp.toLp 2 v : EuclideanSpace ℂ κ) + (WithLp.toLp 2 w : EuclideanSpace ℂ κ) := by
    simp [WithLp.toLp_add]
  rw [h]
  exact norm_add_le _ _

theorem ampNorm_sub_le (v w : κ → ℂ) :
    ampNorm (v - w) ≤ ampNorm v + ampNorm w := by
  rw [ampNorm_eq_norm, ampNorm_eq_norm, ampNorm_eq_norm]
  have h : (WithLp.toLp 2 (v - w) : EuclideanSpace ℂ κ) =
      (WithLp.toLp 2 v : EuclideanSpace ℂ κ) - (WithLp.toLp 2 w : EuclideanSpace ℂ κ) := by
    simp
  rw [h]
  exact norm_sub_le _ _

theorem ampNorm_neg (v : κ → ℂ) : ampNorm (-v) = ampNorm v := by
  rw [ampNorm_eq_norm, ampNorm_eq_norm]
  have h : (WithLp.toLp 2 (-v) : EuclideanSpace ℂ κ) =
      -(WithLp.toLp 2 v : EuclideanSpace ℂ κ) := by
    simp
  rw [h, norm_neg]

/-- The squared Euclidean norm is the real trace of the rank-one kernel. -/
theorem ampNormSq_eq_rankOneMatrix_trace_re (v : κ → ℂ) :
    ampNormSq v = (rankOneMatrix v).trace.re := by
  unfold ampNormSq
  rw [rankOneMatrix_trace, dotProduct, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc := congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := v i))
  simpa [Complex.ofReal_re, mul_comm] using hc

/-- Pushing a matrix through a rank-one kernel on the left. -/
theorem rankOneMatrix_mulVec (M : CMatrix κ) (v : κ → ℂ) :
    rankOneMatrix (M.mulVec v) = M * rankOneMatrix v * star M := by
  have h1 : rankOneMatrix (M.mulVec v) =
      Matrix.vecMulVec (M.mulVec v) (star (M.mulVec v)) := rfl
  rw [h1, Matrix.star_mulVec, ← Matrix.star_eq_conjTranspose]
  rw [← Matrix.vecMulVec_mul (M.mulVec v) (star v) (star M)]
  rw [← Matrix.mul_vecMulVec M v (star v)]
  rfl

theorem ampNormSq_mulVec_eq_trace (M : CMatrix κ) (v : κ → ℂ) :
    ampNormSq (M.mulVec v) = ((M * rankOneMatrix v * star M).trace).re := by
  rw [ampNormSq_eq_rankOneMatrix_trace_re, rankOneMatrix_mulVec]

variable [DecidableEq κ]

/-- Hermitian idempotents are dominated by the identity in Loewner order. -/
theorem le_one_of_isHermitian_idempotent {M : CMatrix κ}
    (hMherm : M.IsHermitian) (hMidem : M * M = M) : M ≤ 1 := by
  rw [Matrix.le_iff]
  have h1m_herm : (1 - M).IsHermitian := Matrix.isHermitian_one.sub hMherm
  have h1m : (1 - M).PosSemidef := by
    have h := Matrix.posSemidef_self_mul_conjTranspose (1 - M)
    have hidem : (1 - M) * (1 - M) = 1 - M := by
      calc
        (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
        _ = 1 - M := by rw [hMidem]; abel
    rwa [← Matrix.star_eq_conjTranspose, star_eq_of_isHermitian h1m_herm, hidem] at h
  exact h1m

/-- A Hermitian idempotent is a contraction in Euclidean norm. -/
theorem ampNormSq_mulVec_projection_le {M : CMatrix κ}
    (hMherm : M.IsHermitian) (hMidem : M * M = M) (v : κ → ℂ) :
    ampNormSq (M.mulVec v) ≤ ampNormSq v := by
  rw [ampNormSq_mulVec_eq_trace, star_eq_of_isHermitian hMherm]
  have hcyc : (M * rankOneMatrix v * M).trace = (rankOneMatrix v * M).trace := by
    rw [Matrix.trace_mul_cycle M (rankOneMatrix v) M, hMidem,
      Matrix.trace_mul_comm M (rankOneMatrix v)]
  have hle : M ≤ 1 := le_one_of_isHermitian_idempotent hMherm hMidem
  have htr := cMatrix_trace_mul_le_of_le_posSemidef_left (rankOneMatrix_pos v) hle
  rw [hcyc]
  simpa [ampNormSq_eq_rankOneMatrix_trace_re] using htr

/-- Left unitary matrix-vector multiplication preserves Euclidean norm. -/
theorem ampNormSq_mulVec_unitary {U : CMatrix κ} (hU : star U * U = 1) (v : κ → ℂ) :
    ampNormSq (U.mulVec v) = ampNormSq v := by
  rw [ampNormSq_mulVec_eq_trace]
  have hcyc : (U * rankOneMatrix v * star U).trace = (rankOneMatrix v).trace := by
    rw [Matrix.trace_mul_cycle U (rankOneMatrix v) (star U)]
    rw [hU, Matrix.one_mul]
  rw [hcyc, ← ampNormSq_eq_rankOneMatrix_trace_re v]

end AmplitudeLayer

/-! ## Target-side application of a matrix to a bipartite amplitude -/

section ApplyTargetLayer

variable {R A : Type*} [Fintype R] [DecidableEq R] [Fintype A] [DecidableEq A]

/-- Apply a target-side matrix `M` to the second factor of an amplitude on `R × A`. -/
def applyTarget (M : CMatrix A) (v : Prod R A → ℂ) : Prod R A → ℂ :=
  fun p => ∑ a' : A, M p.2 a' * v (p.1, a')

omit [Fintype R] [DecidableEq R] [DecidableEq A] in
theorem applyTarget_add (M N : CMatrix A) (v : Prod R A → ℂ) :
    applyTarget (M + N) v = applyTarget M v + applyTarget N v := by
  funext p
  simp [applyTarget, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

omit [Fintype R] [DecidableEq R] [DecidableEq A] in
theorem applyTarget_sub (M N : CMatrix A) (v : Prod R A → ℂ) :
    applyTarget (M - N) v = applyTarget M v - applyTarget N v := by
  funext p
  simp [applyTarget, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

omit [Fintype R] [DecidableEq R] in
theorem applyTarget_one (v : Prod R A → ℂ) :
    applyTarget (1 : CMatrix A) v = v := by
  funext p
  change (Matrix.mulVec (1 : CMatrix A) (fun a' : A => v (p.1, a'))) p.2 = v p
  rw [Matrix.one_mulVec]

omit [Fintype R] [DecidableEq R] [DecidableEq A] in
theorem applyTarget_mul (M N : CMatrix A) (v : Prod R A → ℂ) :
    applyTarget (M * N) v = applyTarget M (applyTarget N v) := by
  funext p
  simp only [applyTarget, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

omit [DecidableEq A] in
theorem applyTarget_eq_kronecker_mulVec (M : CMatrix A) (v : Prod R A → ℂ) :
    applyTarget M v = (Matrix.kronecker (1 : CMatrix R) M).mulVec v := by
  funext p
  symm
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type]
  rw [show applyTarget M v p = ∑ a' : A, M p.2 a' * v (p.1, a') from rfl]
  have hsum1 : (∑ r : R, ∑ a' : A,
      (1 : CMatrix R) p.1 r * M p.2 a' * v (r, a')) =
      ∑ a' : A, M p.2 a' * v (p.1, a') := by
    rw [Finset.sum_eq_single p.1]
    · apply Finset.sum_congr rfl
      intro a' _
      simp
    · intro r _ hr
      have hne : p.1 ≠ r := fun h => hr h.symm
      apply Finset.sum_eq_zero
      intro a' _
      simp [hne]
    · intro hp
      exact absurd (Finset.mem_univ p.1) hp
  exact hsum1

omit [DecidableEq A] in
/-- Left multiplication by `I_R ⊗ M` traces out the reference factor after `M`. -/
theorem partialTraceA_kronecker_one_mul (M : CMatrix A) (X : CMatrix (Prod R A)) :
    partialTraceA (Matrix.kronecker (1 : CMatrix R) M * X) =
      M * partialTraceA X := by
  ext a b
  calc
    partialTraceA (Matrix.kronecker (1 : CMatrix R) M * X) a b
        = ∑ r : R, ∑ q : Prod R A,
            Matrix.kronecker (1 : CMatrix R) M (r, a) q * X q (r, b) := by
          simp only [partialTraceA, Matrix.mul_apply]
    _ = ∑ r : R, ∑ a' : A,
            M a a' * X (r, a') (r, b) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Fintype.sum_prod_type]
          rw [Finset.sum_eq_single r]
          · apply Finset.sum_congr rfl
            intro a' _
            simp [Matrix.kronecker, Matrix.kroneckerMap_apply]
          · intro r' _ hr'
            apply Finset.sum_eq_zero
            intro a' _
            have hne : r ≠ r' := fun h => hr' h.symm
            simp [Matrix.kronecker, Matrix.kroneckerMap_apply, hne]
          · intro hr
            exact absurd (Finset.mem_univ r) hr
    _ = ∑ a' : A, M a a' * ∑ r : R, X (r, a') (r, b) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a' _
          rw [Finset.mul_sum]
    _ = (M * partialTraceA X) a b := by
          simp [partialTraceA, Matrix.mul_apply]

omit [DecidableEq A] in
theorem partialTraceA_rankOne_applyTarget (M : CMatrix A) (v : Prod R A → ℂ) :
    partialTraceA (rankOneMatrix (applyTarget M v)) =
      M * partialTraceA (rankOneMatrix v) * star M := by
  have hstarK : star (Matrix.kronecker (1 : CMatrix R) M) =
      Matrix.kronecker (1 : CMatrix R) (star M) := by
    ext p q
    by_cases h : p.1 = q.1
    · simp [Matrix.star_eq_conjTranspose, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Matrix.one_apply, h]
    · have h' : q.1 ≠ p.1 := fun hh => h hh.symm
      simp [Matrix.star_eq_conjTranspose, Matrix.kronecker, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, h, h']
  rw [applyTarget_eq_kronecker_mulVec, rankOneMatrix_mulVec, hstarK]
  let K : CMatrix (Prod R A) := Matrix.kronecker (1 : CMatrix R) M
  have h1 : partialTraceA (a := R) (b := A)
      ((K * rankOneMatrix v) * Matrix.kronecker (1 : CMatrix R) (star M)) =
      partialTraceA (a := R) (b := A) (K * rankOneMatrix v) * star M := by
    simpa [K] using partialTraceA_mul_kronecker_one_right (a := R) (b := A)
      (K * rankOneMatrix v) (star M)
  have h2 : partialTraceA (a := R) (b := A) (K * rankOneMatrix v) =
      M * partialTraceA (a := R) (b := A) (rankOneMatrix v) := by
    simpa [K] using partialTraceA_kronecker_one_mul M (rankOneMatrix v)
  rw [h1, h2]

omit [DecidableEq A] in
theorem ampNormSq_applyTarget_eq_trace (M : CMatrix A) (v : Prod R A → ℂ) :
    ampNormSq (applyTarget M v) =
      ((M * partialTraceA (rankOneMatrix v) * star M).trace).re := by
  rw [ampNormSq_eq_rankOneMatrix_trace_re,
    ← partialTraceA_trace (a := R) (b := A) (rankOneMatrix (applyTarget M v)),
    partialTraceA_rankOne_applyTarget]

omit [DecidableEq R] in
theorem ampNormSq_applyTarget_projection_le {M : CMatrix A}
    (hMherm : M.IsHermitian) (hMidem : M * M = M) (v : Prod R A → ℂ) :
    ampNormSq (applyTarget M v) ≤ ampNormSq v := by
  have hL : ampNormSq (applyTarget M v) =
      ∑ r : R, ampNormSq (fun a : A => applyTarget M v (r, a)) := by
    unfold ampNormSq
    rw [Fintype.sum_prod_type]
  have hR : ampNormSq v =
      ∑ r : R, ampNormSq (fun a : A => v (r, a)) := by
    unfold ampNormSq
    rw [Fintype.sum_prod_type]
  rw [hL, hR]
  apply Finset.sum_le_sum
  intro r _
  have hrow : (fun a : A => applyTarget M v (r, a)) =
      M.mulVec (fun a : A => v (r, a)) := by
    funext a
    rfl
  rw [hrow]
  exact ampNormSq_mulVec_projection_le hMherm hMidem (fun a : A => v (r, a))

end ApplyTargetLayer

/-! ## Spectral data of finite-dimensional states -/

section StateSpectral

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Unitary whose columns are an eigenbasis of a state. -/
def stateEigenUnitary (ρ : State a) : Matrix.unitaryGroup a ℂ :=
  ρ.pos.isHermitian.eigenvectorUnitary

/-- Eigenvalues of a state in its spectral decomposition. -/
def stateEigenvalues (ρ : State a) : a → ℝ :=
  ρ.pos.isHermitian.eigenvalues

theorem stateEigenUnitary_mul_star (ρ : State a) :
    (stateEigenUnitary ρ : CMatrix a) * star (stateEigenUnitary ρ : CMatrix a) = 1 :=
  Unitary.coe_mul_star_self (stateEigenUnitary ρ)

theorem stateEigenUnitary_star_mul (ρ : State a) :
    star (stateEigenUnitary ρ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a) = 1 :=
  Unitary.coe_star_mul_self (stateEigenUnitary ρ)

theorem state_spectral_decomposition (ρ : State a) :
    ρ.matrix = (stateEigenUnitary ρ : CMatrix a) *
        Matrix.diagonal (fun i => (stateEigenvalues ρ i : ℂ)) *
          star (stateEigenUnitary ρ : CMatrix a) := by
  simpa [stateEigenUnitary, stateEigenvalues, Matrix.IsHermitian.spectral_theorem,
    Unitary.conjStarAlgAut_apply, Function.comp_def] using ρ.pos.isHermitian.spectral_theorem

theorem stateEigenvalues_nonneg (ρ : State a) (i : a) :
    0 ≤ stateEigenvalues ρ i :=
  ρ.pos.eigenvalues_nonneg i

theorem stateEigenvalues_sum (ρ : State a) :
    ∑ i : a, stateEigenvalues ρ i = 1 := by
  have hc : (∑ i : a, ((stateEigenvalues ρ i : ℝ) : ℂ)) = 1 := by
    exact ρ.pos.isHermitian.trace_eq_sum_eigenvalues.symm.trans ρ.trace_eq_one
  exact Complex.ofReal_injective (by simpa using hc)

theorem state_vonNeumann_eq_sum_negLog2 (ρ : State a) :
    ρ.vonNeumann = ∑ i : a, stateEigenvalues ρ i * negLog2 (stateEigenvalues ρ i) := by
  unfold State.vonNeumann negLog2 stateEigenvalues
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [xlog2_eq_mul_log2]
  ring

theorem tensorPower_entryTensorPow (ρ : State a) (n : ℕ) :
    entryTensorPow ρ.matrix n =
      entryTensorPow (stateEigenUnitary ρ : CMatrix a) n *
        Matrix.diagonal (fun x : Fin n → a =>
          ((∏ t : Fin n, stateEigenvalues ρ (x t) : ℝ) : ℂ)) *
        star (entryTensorPow (stateEigenUnitary ρ : CMatrix a) n) := by
  calc
    entryTensorPow ρ.matrix n =
        entryTensorPow ((stateEigenUnitary ρ : CMatrix a) *
          Matrix.diagonal (fun i => (stateEigenvalues ρ i : ℂ)) *
            star (stateEigenUnitary ρ : CMatrix a)) n := by
          rw [state_spectral_decomposition]
    _ = entryTensorPow (stateEigenUnitary ρ : CMatrix a) n *
          entryTensorPow (Matrix.diagonal (fun i => (stateEigenvalues ρ i : ℂ))) n *
            entryTensorPow (star (stateEigenUnitary ρ : CMatrix a)) n := by
          rw [entryTensorPow_mul, entryTensorPow_mul]
    _ = entryTensorPow (stateEigenUnitary ρ : CMatrix a) n *
          Matrix.diagonal (fun x : Fin n → a =>
            ((∏ t : Fin n, stateEigenvalues ρ (x t) : ℝ) : ℂ)) *
          star (entryTensorPow (stateEigenUnitary ρ : CMatrix a) n) := by
          rw [entryTensorPow_diagonal, entryTensorPow_star]

end StateSpectral

/-! ## Spectral overlap weights and the two threshold projectors -/

section ComponentDefinitions

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- Spectral transition weight `r_j = ∑_i p_i |⟨u_i, v_j⟩|² = ⟨v_j, ξ v_j⟩`. -/
def spectralOverlapWeight (ξ ρ : State a) (j : a) : ℝ :=
  ∑ i : a, stateEigenvalues ξ i *
    Complex.normSq ((star (stateEigenUnitary ξ : CMatrix a) *
      (stateEigenUnitary ρ : CMatrix a)) i j)

/-- `v = -Tr(ξ log₂ ρ)` computed in the spectral decomposition of `ρ`. -/
def spectralLogLikelihood (ξ ρ : State a) : ℝ :=
  ∑ j : a, spectralOverlapWeight ξ ρ j * negLog2 (stateEigenvalues ρ j)

/-- Acceptance predicate of the `ξ`-threshold projector `Qₙ`. -/
def componentQCondition (ξ : State a) (δ : ℝ) (n : ℕ) (x : Fin n → a) : Prop :=
  (∏ t : Fin n, stateEigenvalues ξ (x t)) ≤
    (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ)))

/-- Acceptance predicate of the `ρ`-threshold projector `Pₙ`. -/
def componentPCondition (ξ ρ : State a) (δ : ℝ) (n : ℕ) (y : Fin n → a) : Prop :=
  (2 : ℝ) ^ (-((n : ℝ) * (spectralLogLikelihood ξ ρ + δ))) ≤
    ∏ t : Fin n, stateEigenvalues ρ (y t)

/-- The `Qₙ` spectral threshold projector in the eigenbasis of `ξ^{⊗n}`. -/
def componentQProjector (ξ : State a) (δ : ℝ) (n : ℕ) : CMatrix (Fin n → a) := by
  classical
  exact maskMatrix (entryTensorPow (stateEigenUnitary ξ : CMatrix a) n)
    (componentQCondition ξ δ n)

/-- The `Pₙ` spectral threshold projector in the eigenbasis of `ρ^{⊗n}`. -/
def componentPProjector (ξ ρ : State a) (δ : ℝ) (n : ℕ) : CMatrix (Fin n → a) := by
  classical
  exact maskMatrix (entryTensorPow (stateEigenUnitary ρ : CMatrix a) n)
    (componentPCondition ξ ρ δ n)

/-- The prescribed-component operator on the entrywise tensor-power type. -/
def prescribedComponentFin (ξ ρ : State a) (δ : ℝ) (n : ℕ) : CMatrix (Fin n → a) :=
  componentPProjector ξ ρ δ n * componentQProjector ξ δ n * entryTensorPow ξ.matrix n *
    componentQProjector ξ δ n * componentPProjector ξ ρ δ n

/-- The prescribed-component operator on QIT's right-nested tensor power. -/
def prescribedComponent (ξ ρ : State a) (δ : ℝ) (n : ℕ) : CMatrix (TensorPower a n) :=
  (WireFam.matReindex (tensorPowerEquiv (a := a) n)).symm (prescribedComponentFin ξ ρ δ n)

private theorem eigenOverlap_mul_star (ξ ρ : State a) :
    (star (stateEigenUnitary ξ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a)) *
      star (star (stateEigenUnitary ξ : CMatrix a) *
        (stateEigenUnitary ρ : CMatrix a)) = 1 := by
  rw [star_mul, star_star]
  calc
    star (stateEigenUnitary ξ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a) *
        (star (stateEigenUnitary ρ : CMatrix a) * (stateEigenUnitary ξ : CMatrix a))
        = star (stateEigenUnitary ξ : CMatrix a) *
            ((stateEigenUnitary ρ : CMatrix a) * star (stateEigenUnitary ρ : CMatrix a)) *
              (stateEigenUnitary ξ : CMatrix a) := by noncomm_ring
    _ = star (stateEigenUnitary ξ : CMatrix a) * 1 * (stateEigenUnitary ξ : CMatrix a) := by
          rw [stateEigenUnitary_mul_star ρ]
    _ = 1 := by rw [Matrix.mul_one, stateEigenUnitary_star_mul ξ]

private theorem sum_normSq_row_eigenOverlap (ξ ρ : State a) (i : a) :
    ∑ j : a, Complex.normSq
      ((star (stateEigenUnitary ξ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a)) i j) = 1 := by
  classical
  let M : CMatrix a := star (stateEigenUnitary ξ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a)
  have hMright : M * star M = 1 := eigenOverlap_mul_star ξ ρ
  have hstarM : star (star M) * star M = 1 := by simpa [star_star] using hMright
  let e : a → ℂ := Pi.single i (1 : ℂ)
  have hv : (star M).mulVec e = fun j => star (M i j) := by
    funext j
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  calc
    (∑ j : a, Complex.normSq ((star (stateEigenUnitary ξ : CMatrix a) *
        (stateEigenUnitary ρ : CMatrix a)) i j))
        = ∑ j : a, Complex.normSq (M i j) := rfl
    _ = ∑ j : a, Complex.normSq (star (M i j)) := by
          apply Finset.sum_congr rfl
          intro j _
          simp
    _ = ∑ j : a, Complex.normSq (((star M).mulVec e) j) := by rw [hv]
    _ = ampNormSq e := ampNormSq_mulVec_unitary hstarM e
    _ = 1 := by
          unfold ampNormSq
          rw [Finset.sum_eq_single i]
          · simp [e]
          · intro j _ hji
            simp [e, hji]
          · intro hi
            exact absurd (Finset.mem_univ i) hi

theorem sum_spectralOverlapWeight (ξ ρ : State a) :
    ∑ j : a, spectralOverlapWeight ξ ρ j = 1 := by
  unfold spectralOverlapWeight
  rw [Finset.sum_comm]
  calc
    (∑ i : a, ∑ j : a, stateEigenvalues ξ i * Complex.normSq
        ((star (stateEigenUnitary ξ : CMatrix a) *
          (stateEigenUnitary ρ : CMatrix a)) i j))
        = ∑ i : a, stateEigenvalues ξ i *
            (∑ j : a, Complex.normSq ((star (stateEigenUnitary ξ : CMatrix a) *
              (stateEigenUnitary ρ : CMatrix a)) i j)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
    _ = ∑ i : a, stateEigenvalues ξ i * 1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [sum_normSq_row_eigenOverlap ξ ρ i]
    _ = 1 := by simpa using stateEigenvalues_sum ξ

theorem spectralOverlapWeight_nonneg (ξ ρ : State a) (j : a) :
    0 ≤ spectralOverlapWeight ξ ρ j :=
  Finset.sum_nonneg fun i _ =>
    mul_nonneg (stateEigenvalues_nonneg ξ i) (Complex.normSq_nonneg _)

theorem spectralOverlapWeight_self (ρ : State a) (j : a) :
    spectralOverlapWeight ρ ρ j = stateEigenvalues ρ j := by
  classical
  unfold spectralOverlapWeight
  have hUU : star (stateEigenUnitary ρ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a) = 1 :=
    stateEigenUnitary_star_mul ρ
  rw [hUU]
  have hterm : ∀ i : a,
      stateEigenvalues ρ i * Complex.normSq ((1 : CMatrix a) i j) =
        if i = j then stateEigenvalues ρ i else 0 := by
    intro i
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  simp_rw [hterm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro x _ hxj
    simp [hxj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem spectralLogLikelihood_self (ρ : State a) :
    spectralLogLikelihood ρ ρ = ρ.vonNeumann := by
  unfold spectralLogLikelihood
  simp_rw [spectralOverlapWeight_self]
  exact (state_vonNeumann_eq_sum_negLog2 ρ).symm

theorem spectralOverlapWeight_eq_zero_of_eigenvalue_zero
    (ξ ρ : State a) (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {j : a}
    (hq : stateEigenvalues ρ j = 0) :
    spectralOverlapWeight ξ ρ j = 0 := by
  classical
  let U : CMatrix a := stateEigenUnitary ξ
  let V : CMatrix a := stateEigenUnitary ρ
  let M : CMatrix a := star U * V
  let e : a → ℂ := Pi.single j (1 : ℂ)
  let v : a → ℂ := V.mulVec e
  have hVstarV : star V * V = 1 := stateEigenUnitary_star_mul ρ
  have hρv : ρ.matrix.mulVec v = 0 := by
    let D : CMatrix a := Matrix.diagonal (fun i => (stateEigenvalues ρ i : ℂ))
    have hD : D.mulVec e = 0 := by
      funext i
      rw [Matrix.mulVec, dotProduct]
      by_cases hij : i = j
      · subst hij
        simp [D, Matrix.diagonal_apply, e, hq]
      · simp [D, Matrix.diagonal_apply, e, Pi.single_apply, hij]
    have hinner : (star V).mulVec (V.mulVec e) = e := by
      rw [Matrix.mulVec_mulVec, hVstarV, Matrix.one_mulVec]
    rw [state_spectral_decomposition ρ]
    change ((V * D) * star V).mulVec (V.mulVec e) = 0
    calc
      ((V * D) * star V).mulVec (V.mulVec e)
          = V.mulVec ((D * star V).mulVec (V.mulVec e)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      _ = V.mulVec (D.mulVec ((star V).mulVec (V.mulVec e))) := by
              rw [← Matrix.mulVec_mulVec]
      _ = V.mulVec (D.mulVec e) := by rw [hinner]
      _ = 0 := by rw [hD, Matrix.mulVec_zero]
  have hξv : ξ.matrix.mulVec v = 0 := hSupp v hρv
  have hstarUξ : star U * ξ.matrix =
      Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ)) * star U := by
    rw [state_spectral_decomposition ξ]
    change star U * ((U * Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))) * star U) = _
    rw [← Matrix.mul_assoc (star U) (U * Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))) (star U)]
    rw [← Matrix.mul_assoc (star U) U (Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))),
      stateEigenUnitary_star_mul ξ, Matrix.one_mul]
  have hcol : (star U * V).mulVec e = fun i => (star U * V) i j := by
    funext i
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have hzero : (Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))).mulVec
      ((star U * V).mulVec e) = 0 := by
    calc
      (Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))).mulVec ((star U * V).mulVec e)
          = ((Matrix.diagonal (fun i => (stateEigenvalues ξ i : ℂ))) * (star U * V)).mulVec e := by
            rw [Matrix.mulVec_mulVec]
      _ = ((star U * ξ.matrix) * V).mulVec e := by
            rw [← Matrix.mul_assoc (Matrix.diagonal _) (star U) V, ← hstarUξ]
      _ = (star U * (ξ.matrix * V)).mulVec e := by rw [Matrix.mul_assoc]
      _ = (star U).mulVec ((ξ.matrix * V).mulVec e) := by rw [← Matrix.mulVec_mulVec]
      _ = (star U).mulVec (ξ.matrix.mulVec (V.mulVec e)) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hξv]; simp
  rw [hcol] at hzero
  have hDprod : ∀ i : a, ((stateEigenvalues ξ i : ℝ) : ℂ) * M i j = 0 := by
    intro i
    have hi := congrFun hzero i
    rw [Matrix.mulVec, dotProduct] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa [Matrix.diagonal_apply, M] using hi
    · intro k _ hki
      have hik : i ≠ k := fun h => hki h.symm
      simp [hik]
    · intro h
      exact absurd (Finset.mem_univ i) h
  unfold spectralOverlapWeight
  apply Finset.sum_eq_zero
  intro i _
  have hterm : stateEigenvalues ξ i * Complex.normSq (M i j) = 0 := by
    by_cases hp : stateEigenvalues ξ i = 0
    · simp [hp]
    · have hpC : ((stateEigenvalues ξ i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp
      have hMC : M i j = 0 := (mul_eq_zero.mp (hDprod i)).resolve_left hpC
      simp [hMC]
  simpa [M] using hterm

end ComponentDefinitions

/-! ## Trace identities and acceptance-probability convergence -/

section ComponentTraceConvergence

variable {a : Type u} [Fintype a] [DecidableEq a]

private lemma normSq_prod_fin : ∀ (n : ℕ) (f : Fin n → ℂ),
    Complex.normSq (∏ t : Fin n, f t) = ∏ t : Fin n, Complex.normSq (f t)
  | 0, _ => by simp
  | n + 1, f => by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Complex.normSq_mul,
        normSq_prod_fin n (fun t => f t.succ)]

private lemma log2_lt_log2_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    log2 x < log2 y := by
  have hy : 0 < y := hx.trans hxy
  by_contra h
  push Not at h
  have hle : y ≤ x := by
    calc
      y = (2 : ℝ) ^ log2 y := (rpow_two_log2_pos hy).symm
      _ ≤ (2 : ℝ) ^ log2 x := Real.rpow_le_rpow_of_exponent_le (by norm_num) h
      _ = x := rpow_two_log2_pos hx
  exact not_lt.mpr hle hxy

private lemma seqScore_negLog2_eq {α : Type*} [Fintype α] (w : α → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (n : ℕ) (x : Fin n → α)
    (hpos : 0 < ∏ t : Fin n, w (x t)) :
    seqScore (fun i => negLog2 (w i)) n x = -log2 (∏ t : Fin n, w (x t)) := by
  have hfac : ∀ t : Fin n, 0 < w (x t) := by
    intro t
    rcases lt_or_eq_of_le (hw0 (x t)) with ht | ht
    · exact ht
    · exfalso
      have hzero : (∏ s : Fin n, w (x s)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) ht.symm
      rw [hzero] at hpos
      exact lt_irrefl 0 hpos
  have hlog : log2 (∏ t : Fin n, w (x t)) = ∑ t : Fin n, log2 (w (x t)) := by
    unfold log2
    rw [Real.log_prod (fun t _ => (hfac t).ne'), Finset.sum_div]
  calc
    seqScore (fun i => negLog2 (w i)) n x
        = ∑ t : Fin n, (-log2 (w (x t))) := by
            unfold seqScore negLog2
            rfl
    _ = -∑ t : Fin n, log2 (w (x t)) := by rw [Finset.sum_neg_distrib]
    _ = -log2 (∏ t : Fin n, w (x t)) := by rw [hlog]

theorem componentQProjector_posSemidef (ξ : State a) (δ : ℝ) (n : ℕ) :
    (componentQProjector ξ δ n).PosSemidef := by
  classical
  unfold componentQProjector
  exact maskMatrix_posSemidef _ _

theorem componentQProjector_isHermitian (ξ : State a) (δ : ℝ) (n : ℕ) :
    (componentQProjector ξ δ n).IsHermitian :=
  (componentQProjector_posSemidef ξ δ n).1

theorem componentQProjector_idempotent (ξ : State a) (δ : ℝ) (n : ℕ) :
    componentQProjector ξ δ n * componentQProjector ξ δ n =
      componentQProjector ξ δ n := by
  classical
  unfold componentQProjector
  exact maskMatrix_idempotent _ _ (entryTensorPow_star_mul (stateEigenUnitary_star_mul ξ) n)

theorem componentQProjector_le_one (ξ : State a) (δ : ℝ) (n : ℕ) :
    componentQProjector ξ δ n ≤ 1 := by
  classical
  unfold componentQProjector
  exact maskMatrix_le_one _ _ (entryTensorPow_mul_star (stateEigenUnitary_mul_star ξ) n)

theorem componentPProjector_posSemidef (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (componentPProjector ξ ρ δ n).PosSemidef := by
  classical
  unfold componentPProjector
  exact maskMatrix_posSemidef _ _

theorem componentPProjector_isHermitian (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (componentPProjector ξ ρ δ n).IsHermitian :=
  (componentPProjector_posSemidef ξ ρ δ n).1

theorem componentPProjector_idempotent (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    componentPProjector ξ ρ δ n * componentPProjector ξ ρ δ n =
      componentPProjector ξ ρ δ n := by
  classical
  unfold componentPProjector
  exact maskMatrix_idempotent _ _ (entryTensorPow_star_mul (stateEigenUnitary_star_mul ρ) n)

theorem componentPProjector_le_one (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    componentPProjector ξ ρ δ n ≤ 1 := by
  classical
  unfold componentPProjector
  exact maskMatrix_le_one _ _ (entryTensorPow_mul_star (stateEigenUnitary_mul_star ρ) n)

theorem trace_entryTensorPow_mul_componentQProjector_re
    (ξ : State a) (δ : ℝ) (n : ℕ) :
    ((entryTensorPow ξ.matrix n * componentQProjector ξ δ n).trace).re =
      ∑ x : Fin n → a,
        (∏ t : Fin n, stateEigenvalues ξ (x t)) *
          (if componentQCondition ξ δ n x then (1 : ℝ) else 0) := by
  classical
  let U : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ξ : CMatrix a) n
  let dp : (Fin n → a) → ℝ := fun x => ∏ t : Fin n, stateEigenvalues ξ (x t)
  have hXi : entryTensorPow ξ.matrix n =
      U * Matrix.diagonal (fun x => (dp x : ℂ)) * star U :=
    tensorPower_entryTensorPow ξ n
  have hQ : componentQProjector ξ δ n =
      U * Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0) *
        star U := by
    unfold componentQProjector maskMatrix diagIndicator
    rfl
  have hUW : star U * U = 1 :=
    entryTensorPow_star_mul (stateEigenUnitary_star_mul ξ) n
  have hmul :
      (U * Matrix.diagonal (fun x => (dp x : ℂ)) * star U) *
        (U * Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0) *
          star U) =
      U * Matrix.diagonal (fun x => ((dp x *
        (if componentQCondition ξ δ n x then (1 : ℝ) else 0) : ℝ) : ℂ)) * star U := by
    calc
      (U * Matrix.diagonal (fun x => (dp x : ℂ)) * star U) *
          (U * Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0) *
            star U)
          = U * Matrix.diagonal (fun x => (dp x : ℂ)) * (star U * U) *
              Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0) *
                star U := by noncomm_ring
      _ = U * Matrix.diagonal (fun x => (dp x : ℂ)) * 1 *
              Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0) *
                star U := by rw [hUW]
      _ = U * (Matrix.diagonal (fun x => (dp x : ℂ)) *
              Matrix.diagonal (fun x => if componentQCondition ξ δ n x then (1 : ℂ) else 0)) *
                star U := by
            rw [Matrix.mul_one]
            noncomm_ring
      _ = U * Matrix.diagonal (fun x => ((dp x *
              (if componentQCondition ξ δ n x then (1 : ℝ) else 0) : ℝ) : ℂ)) * star U := by
            rw [Matrix.diagonal_mul_diagonal]
            congr 2
            funext x y
            by_cases hxy : x = y
            · subst hxy
              by_cases h : componentQCondition ξ δ n x <;> simp [h]
            · simp [hxy]
  rw [hXi, hQ, hmul, trace_conj_real_diagonal_re U hUW]

theorem trace_entryTensorPow_mul_componentPProjector_re
    (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    ((entryTensorPow ξ.matrix n * componentPProjector ξ ρ δ n).trace).re =
      ∑ y : Fin n → a,
        (if componentPCondition ξ ρ δ n y then (1 : ℝ) else 0) *
          ∏ t : Fin n, spectralOverlapWeight ξ ρ (y t) := by
  classical
  let U : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ξ : CMatrix a) n
  let V : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ρ : CMatrix a) n
  let dp : (Fin n → a) → ℝ := fun x => ∏ t : Fin n, stateEigenvalues ξ (x t)
  let M : CMatrix a := star (stateEigenUnitary ξ : CMatrix a) * (stateEigenUnitary ρ : CMatrix a)
  have hXi : entryTensorPow ξ.matrix n =
      U * Matrix.diagonal (fun x => (dp x : ℂ)) * star U := tensorPower_entryTensorPow ξ n
  let dP : (Fin n → a) → ℝ := fun y =>
    if componentPCondition ξ ρ δ n y then (1 : ℝ) else 0
  have hdiagP :
      Matrix.diagonal (fun y => if componentPCondition ξ ρ δ n y then (1 : ℂ) else 0) =
        Matrix.diagonal (fun y => (dP y : ℂ)) := by
    ext y z
    by_cases hyz : y = z
    · subst hyz
      by_cases h : componentPCondition ξ ρ δ n y <;> simp [dP, h]
    · simp [hyz]
  have hPraw : componentPProjector ξ ρ δ n =
      V * Matrix.diagonal (fun y => if componentPCondition ξ ρ δ n y then (1 : ℂ) else 0) *
        star V := by
    unfold componentPProjector maskMatrix diagIndicator
    rfl
  have hP : componentPProjector ξ ρ δ n =
      V * Matrix.diagonal (fun y => (dP y : ℂ)) * star V := by
    rw [hPraw, hdiagP]
  have hUV : star U * V = entryTensorPow M n := by
    rw [← entryTensorPow_star, ← entryTensorPow_mul]
  rw [hXi, hP, trace_conj_diag_mul_conj_diag_re U V dp dP]
  rw [hUV]
  calc
    (∑ x : Fin n → a, ∑ y : Fin n → a, dp x *
        dP y * Complex.normSq (entryTensorPow M n x y))
        = ∑ x : Fin n → a, ∑ y : Fin n → a, dp x *
            dP y * ∏ t : Fin n, Complex.normSq (M (x t) (y t)) := by
          apply Finset.sum_congr rfl; intro x _
          apply Finset.sum_congr rfl; intro y _
          rw [entryTensorPow_apply, normSq_prod_fin]
    _ = ∑ y : Fin n → a, dP y *
          ∑ x : Fin n → a, dp x *
            ∏ t : Fin n, Complex.normSq (M (x t) (y t)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro y _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro x _
          ring
    _ = ∑ y : Fin n → a, dP y *
          ∑ x : Fin n → a, ∏ t : Fin n,
            (stateEigenvalues ξ (x t) * Complex.normSq (M (x t) (y t))) := by
          apply Finset.sum_congr rfl; intro y _
          apply congrArg (fun z => dP y * z)
          apply Finset.sum_congr rfl; intro x _
          unfold dp
          rw [Finset.prod_mul_distrib]
    _ = ∑ y : Fin n → a, dP y *
          ∏ t : Fin n, ∑ i : a,
            stateEigenvalues ξ i * Complex.normSq (M i (y t)) := by
          apply Finset.sum_congr rfl; intro y _
          apply congrArg (fun z => dP y * z)
          exact (Fintype.prod_sum (fun (t : Fin n) (i : a) =>
            stateEigenvalues ξ i * Complex.normSq (M i (y t)))).symm
    _ = ∑ y : Fin n → a, dP y *
          ∏ t : Fin n, spectralOverlapWeight ξ ρ (y t) := by
          apply Finset.sum_congr rfl; intro y _
          apply congrArg (fun z => dP y * z)
          rfl

theorem tendsto_trace_entryTensorPow_mul_componentQProjector_re
    (ξ : State a) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      ((entryTensorPow ξ.matrix n * componentQProjector ξ δ n).trace).re)
      atTop (𝓝 1) := by
  classical
  let p : a → ℝ := stateEigenvalues ξ
  let g : a → ℝ := fun i => negLog2 (p i)
  have hp0 : ∀ i, 0 ≤ p i := fun i => stateEigenvalues_nonneg ξ i
  have hpsum : ∑ i : a, p i = 1 := stateEigenvalues_sum ξ
  have hu : ∑ i : a, p i * g i = ξ.vonNeumann :=
    (state_vonNeumann_eq_sum_negLog2 ξ).symm
  have hlower := tendsto_seqWeight_dev_lower_zero (w := p) (g := g) hp0 hpsum hδ
  rw [hu] at hlower
  let T : ℕ → ℝ := fun n => ∑ x : Fin n → a,
    if seqScore g n x ≤ (n : ℝ) * (ξ.vonNeumann - δ)
      then seqWeight p n x else 0
  have hT : Tendsto T atTop (𝓝 0) := hlower
  have hinclusion : ∀ n : ℕ,
      (∑ x : Fin n → a, seqWeight p n x *
        (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0)) ≤ T n := by
    intro n
    apply Finset.sum_le_sum
    intro x _
    by_cases hacc : componentQCondition ξ δ n x
    · have hL : seqWeight p n x *
          (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0) = 0 := by
        rw [ite_eq_right (fun hn => hn hacc), mul_zero]
      rw [hL]
      split_ifs with hu
      · exact seqWeight_nonneg hp0 n x
      · norm_num
    · have hthr : 0 < (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hnot : ¬ (seqWeight p n x ≤
          (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ)))) := by
        simpa [componentQCondition, seqWeight, p] using hacc
      have hgt : (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ))) <
          seqWeight p n x := lt_of_not_ge hnot
      have hprod : (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ))) <
          ∏ t : Fin n, p (x t) := by
        simpa [seqWeight] using hgt
      have hpos : 0 < ∏ t : Fin n, p (x t) := hthr.trans hprod
      have hscore : seqScore g n x = -log2 (∏ t : Fin n, p (x t)) :=
        seqScore_negLog2_eq p hp0 n x hpos
      have hloggt : -((n : ℝ) * (ξ.vonNeumann - δ)) <
          log2 (∏ t : Fin n, p (x t)) := by
        have h := log2_lt_log2_of_pos hthr hprod
        simpa [log2_two_rpow] using h
      have hle : seqScore g n x ≤ (n : ℝ) * (ξ.vonNeumann - δ) := by
        rw [hscore]
        linarith
      simp only [hacc, not_false_eq_true, ↓reduceIte, mul_one, hle, ↓reduceIte]
      simp [seqWeight, p]
  have hR : Tendsto (fun n : ℕ => ∑ x : Fin n → a, seqWeight p n x *
      (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hT
    · exact Eventually.of_forall fun n => Finset.sum_nonneg fun x _ => by
        apply mul_nonneg (seqWeight_nonneg hp0 n x)
        split_ifs <;> norm_num
    · exact Eventually.of_forall hinclusion
  have hident : ∀ n : ℕ,
      ((entryTensorPow ξ.matrix n * componentQProjector ξ δ n).trace).re =
        1 - ∑ x : Fin n → a, seqWeight p n x *
          (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0) := by
    intro n
    rw [trace_entryTensorPow_mul_componentQProjector_re]
    have hsum := sum_seqWeight (w := p) hpsum n
    have hsplit : (∑ x : Fin n → a,
        (∏ t : Fin n, stateEigenvalues ξ (x t)) *
          (if componentQCondition ξ δ n x then (1 : ℝ) else 0)) +
        (∑ x : Fin n → a, seqWeight p n x *
          (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0)) =
        ∑ x : Fin n → a, seqWeight p n x := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : componentQCondition ξ δ n x
      · rw [ite_eq_left h, ite_eq_right (fun hn => hn h), mul_one, mul_zero, add_zero]
        simp only [seqWeight, p]
      · rw [ite_eq_right h, ite_eq_left h, mul_zero, mul_one, zero_add]
    rw [hsum] at hsplit
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      1 - ∑ x : Fin n → a, seqWeight p n x *
        (if ¬ componentQCondition ξ δ n x then (1 : ℝ) else 0)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hR
  rw [sub_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun n => (hident n).symm)

theorem tendsto_trace_entryTensorPow_mul_componentPProjector_re
    (ξ ρ : State a) (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      ((entryTensorPow ξ.matrix n * componentPProjector ξ ρ δ n).trace).re)
      atTop (𝓝 1) := by
  classical
  let w : a → ℝ := spectralOverlapWeight ξ ρ
  let g : a → ℝ := fun j => negLog2 (stateEigenvalues ρ j)
  have hw0 : ∀ j, 0 ≤ w j := fun j => spectralOverlapWeight_nonneg ξ ρ j
  have hwsum : ∑ j : a, w j = 1 := sum_spectralOverlapWeight ξ ρ
  have hv : ∑ j : a, w j * g j = spectralLogLikelihood ξ ρ := rfl
  have hupper := tendsto_seqWeight_dev_upper_zero (w := w) (g := g) hw0 hwsum hδ
  rw [hv] at hupper
  let U : ℕ → ℝ := fun n => ∑ y : Fin n → a,
    if (n : ℝ) * (spectralLogLikelihood ξ ρ + δ) ≤ seqScore g n y
      then seqWeight w n y else 0
  have hU : Tendsto U atTop (𝓝 0) := hupper
  have hinclusion : ∀ n : ℕ,
      (∑ y : Fin n → a, seqWeight w n y *
        (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0)) ≤ U n := by
    intro n
    apply Finset.sum_le_sum
    intro y _
    by_cases hacc : componentPCondition ξ ρ δ n y
    · have hzero : (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0) = 0 := by
        simp [hacc]
      rw [hzero, mul_zero]
      split_ifs with hu
      · exact seqWeight_nonneg hw0 n y
      · norm_num
    · rw [ite_eq_left hacc, mul_one]
      have hlt : ∏ t : Fin n, stateEigenvalues ρ (y t) <
          (2 : ℝ) ^ (-((n : ℝ) * (spectralLogLikelihood ξ ρ + δ))) := by
        have hnot : ¬ ((2 : ℝ) ^ (-((n : ℝ) * (spectralLogLikelihood ξ ρ + δ))) ≤
            ∏ t : Fin n, stateEigenvalues ρ (y t)) := by
          simpa [componentPCondition] using hacc
        exact lt_of_not_ge hnot
      by_cases hprod0 : (∏ t : Fin n, stateEigenvalues ρ (y t)) = 0
      · have hsome : ∃ t : Fin n, stateEigenvalues ρ (y t) = 0 := by
          by_contra h
          push Not at h
          have hpos : 0 < ∏ t : Fin n, stateEigenvalues ρ (y t) :=
            Finset.prod_pos fun t _ =>
              lt_of_le_of_ne (stateEigenvalues_nonneg ρ (y t)) (Ne.symm (h t))
          exact hpos.ne' hprod0
        obtain ⟨t, ht⟩ := hsome
        have hwt : w (y t) = 0 :=
          spectralOverlapWeight_eq_zero_of_eigenvalue_zero ξ ρ hSupp ht
        have hW0 : seqWeight w n y = 0 := by
          unfold seqWeight
          exact Finset.prod_eq_zero (Finset.mem_univ t) hwt
        simp [hW0]
      · have hpos : 0 < ∏ t : Fin n, stateEigenvalues ρ (y t) :=
          lt_of_le_of_ne
            (Finset.prod_nonneg fun t _ => stateEigenvalues_nonneg ρ (y t))
            (Ne.symm hprod0)
        have hscore : seqScore g n y = -log2 (∏ t : Fin n, stateEigenvalues ρ (y t)) :=
          seqScore_negLog2_eq (stateEigenvalues ρ) (stateEigenvalues_nonneg ρ) n y hpos
        have hloglt : log2 (∏ t : Fin n, stateEigenvalues ρ (y t)) <
            -((n : ℝ) * (spectralLogLikelihood ξ ρ + δ)) := by
          have h := log2_lt_log2_of_pos hpos hlt
          simpa [log2_two_rpow] using h
        have hge : (n : ℝ) * (spectralLogLikelihood ξ ρ + δ) ≤ seqScore g n y := by
          rw [hscore]
          linarith
        rw [ite_eq_left hge]
  have hR : Tendsto (fun n : ℕ => ∑ y : Fin n → a, seqWeight w n y *
      (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hU
    · exact Eventually.of_forall fun n => Finset.sum_nonneg fun y _ => by
        apply mul_nonneg (seqWeight_nonneg hw0 n y)
        split_ifs <;> norm_num
    · exact Eventually.of_forall hinclusion
  have hident : ∀ n : ℕ,
      ((entryTensorPow ξ.matrix n * componentPProjector ξ ρ δ n).trace).re =
        1 - ∑ y : Fin n → a, seqWeight w n y *
          (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0) := by
    intro n
    rw [trace_entryTensorPow_mul_componentPProjector_re]
    have hsum := sum_seqWeight (w := w) hwsum n
    have hsplit : (∑ y : Fin n → a,
        (if componentPCondition ξ ρ δ n y then (1 : ℝ) else 0) *
          ∏ t : Fin n, spectralOverlapWeight ξ ρ (y t)) +
        (∑ y : Fin n → a, seqWeight w n y *
          (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0)) =
        ∑ y : Fin n → a, seqWeight w n y := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : componentPCondition ξ ρ δ n y
      · rw [ite_eq_left h, ite_eq_right (fun hn => hn h), one_mul, mul_zero, add_zero]
        simp only [seqWeight, w]
      · rw [ite_eq_right h, ite_eq_left h, zero_mul, mul_one, zero_add]
    rw [hsum] at hsplit
    linarith
  have hlim : Tendsto (fun n : ℕ =>
      1 - ∑ y : Fin n → a, seqWeight w n y *
        (if ¬ componentPCondition ξ ρ δ n y then (1 : ℝ) else 0)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hR
  rw [sub_zero] at hlim
  exact hlim.congr' (Eventually.of_forall fun n => (hident n).symm)

theorem entryTensorPow_state_posSemidef (ρ : State a) (n : ℕ) :
    (entryTensorPow ρ.matrix n).PosSemidef := by
  rw [tensorPower_entryTensorPow ρ n]
  exact conj_diagonal_nonneg_posSemidef _ _
    (fun x => Finset.prod_nonneg fun t _ => stateEigenvalues_nonneg ρ (x t))

theorem entryTensorPow_state_trace_re (ρ : State a) (n : ℕ) :
    (entryTensorPow ρ.matrix n).trace.re = 1 := by
  rw [tensorPower_entryTensorPow ρ n]
  rw [trace_conj_real_diagonal_re _
    (entryTensorPow_star_mul (stateEigenUnitary_star_mul ρ) n)]
  simpa [seqWeight] using sum_seqWeight (w := stateEigenvalues ρ)
    (stateEigenvalues_sum ρ) n

theorem componentQProjector_compress_le (ξ : State a) (δ : ℝ) (n : ℕ) :
    componentQProjector ξ δ n * entryTensorPow ξ.matrix n *
        componentQProjector ξ δ n ≤
      (((2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ))) : ℝ) : ℂ) •
        componentQProjector ξ δ n := by
  classical
  let U : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ξ : CMatrix a) n
  have hUl : star U * U = 1 :=
    entryTensorPow_star_mul (stateEigenUnitary_star_mul ξ) n
  have hQ : componentQProjector ξ δ n =
      maskMatrix U (componentQCondition ξ δ n) := by
    unfold componentQProjector
    rfl
  rw [hQ, tensorPower_entryTensorPow ξ n]
  exact maskMatrix_mul_diagConj_mul_maskMatrix_le U hUl (componentQCondition ξ δ n)
    (fun x => ∏ t : Fin n, stateEigenvalues ξ (x t))
    ((2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ))))
    (fun x hx => hx)

theorem componentPProjector_le_scaled (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    componentPProjector ξ ρ δ n ≤
      (((2 : ℝ) ^ ((n : ℝ) * (spectralLogLikelihood ξ ρ + δ)) : ℝ) : ℂ) •
        entryTensorPow ρ.matrix n := by
  classical
  let V : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ρ : CMatrix a) n
  let t : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (spectralLogLikelihood ξ ρ + δ)))
  have ht : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have hP : componentPProjector ξ ρ δ n =
      maskMatrix V (componentPCondition ξ ρ δ n) := by
    unfold componentPProjector
    rfl
  have hle := maskMatrix_le_inv_mul_diagConj V (componentPCondition ξ ρ δ n)
    (fun y => ∏ t' : Fin n, stateEigenvalues ρ (y t')) t ht
    (fun y => Finset.prod_nonneg fun t' _ => stateEigenvalues_nonneg ρ (y t'))
    (fun y hy => hy)
  have hle' : maskMatrix V (componentPCondition ξ ρ δ n) ≤
      ((t⁻¹ : ℝ) : ℂ) • entryTensorPow ρ.matrix n := by
    have hρ : entryTensorPow ρ.matrix n =
        V * Matrix.diagonal (fun y : Fin n → a =>
          ((∏ t' : Fin n, stateEigenvalues ρ (y t') : ℝ) : ℂ)) * star V :=
      tensorPower_entryTensorPow ρ n
    rw [hρ]
    exact hle
  have htinv : t⁻¹ = (2 : ℝ) ^ ((n : ℝ) * (spectralLogLikelihood ξ ρ + δ)) := by
    unfold t
    rw [show (2 : ℝ) ^ (-((n : ℝ) * (spectralLogLikelihood ξ ρ + δ))) =
        ((2 : ℝ) ^ ((n : ℝ) * (spectralLogLikelihood ξ ρ + δ)))⁻¹ from
        Real.rpow_neg (by norm_num) _]
    simp
  rw [hP]
  rw [htinv] at hle'
  exact hle'

theorem prescribedComponentFin_posSemidef (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (prescribedComponentFin ξ ρ δ n).PosSemidef := by
  classical
  let P := componentPProjector ξ ρ δ n
  let Q := componentQProjector ξ δ n
  have hP : star P = P :=
    star_eq_of_isHermitian (componentPProjector_isHermitian ξ ρ δ n)
  have hQ : star Q = Q :=
    star_eq_of_isHermitian (componentQProjector_isHermitian ξ δ n)
  have hXi := entryTensorPow_state_posSemidef ξ n
  have h := hXi.mul_mul_conjTranspose_same (P * Q)
  rw [← Matrix.star_eq_conjTranspose] at h
  have hEq : (P * Q) * entryTensorPow ξ.matrix n * star (P * Q) =
      prescribedComponentFin ξ ρ δ n := by
    rw [star_mul, hP, hQ]
    unfold prescribedComponentFin
    change P * Q * entryTensorPow ξ.matrix n * (Q * P) =
      P * Q * entryTensorPow ξ.matrix n * Q * P
    noncomm_ring
  rwa [hEq] at h

theorem prescribedComponentFin_trace_re_le_one (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (prescribedComponentFin ξ ρ δ n).trace.re ≤ 1 := by
  classical
  let P := componentPProjector ξ ρ δ n
  let Q := componentQProjector ξ δ n
  let Xi := entryTensorPow ξ.matrix n
  have hPherm : P.IsHermitian := componentPProjector_isHermitian ξ ρ δ n
  have hQherm : Q.IsHermitian := componentQProjector_isHermitian ξ δ n
  have hPidem : P * P = P := componentPProjector_idempotent ξ ρ δ n
  have hQle : Q ≤ 1 := componentQProjector_le_one ξ δ n
  have hPle : P ≤ 1 := componentPProjector_le_one ξ ρ δ n
  have hQPQ : Q * P * Q ≤ 1 := by
    calc
      Q * P * Q ≤ Q * 1 * Q := sandwich_le_one_mul hQherm hPle
      _ = Q * Q := by rw [Matrix.mul_one]
      _ = Q := componentQProjector_idempotent ξ δ n
      _ ≤ 1 := hQle
  have hcyc : (prescribedComponentFin ξ ρ δ n).trace = (Xi * (Q * P * Q)).trace := by
    unfold prescribedComponentFin
    change (P * Q * Xi * Q * P).trace = _
    calc
      (P * Q * Xi * Q * P).trace
          = (P * Q * (Xi * Q * P)).trace := by
              apply congrArg Matrix.trace
              simp only [Matrix.mul_assoc]
      _ = ((Xi * Q * P) * P * Q).trace := by
              rw [Matrix.trace_mul_cycle P Q (Xi * Q * P)]
      _ = (Xi * (Q * P * Q)).trace := by
              apply congrArg Matrix.trace
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc P P Q, hPidem]
  have hle := cMatrix_trace_mul_le_of_le_posSemidef_left
    (entryTensorPow_state_posSemidef ξ n) hQPQ
  rw [Matrix.mul_one, entryTensorPow_state_trace_re ξ n] at hle
  rw [hcyc]
  exact hle

theorem prescribedComponentFin_le_scaled_entry
    (ξ ρ : State a) {δ rate : ℝ}
    (hgap : spectralLogLikelihood ξ ρ - ξ.vonNeumann + 2 * δ ≤ rate) (n : ℕ) :
    prescribedComponentFin ξ ρ δ n ≤
      (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • entryTensorPow ρ.matrix n := by
  classical
  let Q := componentQProjector ξ δ n
  let P := componentPProjector ξ ρ δ n
  let Xi := entryTensorPow ξ.matrix n
  let Xρ := entryTensorPow ρ.matrix n
  let qScale : ℝ := (2 : ℝ) ^ (-((n : ℝ) * (ξ.vonNeumann - δ)))
  let pScale : ℝ := (2 : ℝ) ^ ((n : ℝ) * (spectralLogLikelihood ξ ρ + δ))
  have hqpos : 0 ≤ qScale := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hPherm : P.IsHermitian := componentPProjector_isHermitian ξ ρ δ n
  have hPidem : P * P = P := componentPProjector_idempotent ξ ρ δ n
  have hQle : Q ≤ 1 := componentQProjector_le_one ξ δ n
  have hQc : Q * Xi * Q ≤ ((qScale : ℝ) : ℂ) • Q := by
    simpa [Q, Xi, qScale] using componentQProjector_compress_le ξ δ n
  have hPle : P ≤ ((pScale : ℝ) : ℂ) • Xρ := by
    simpa [P, Xρ, pScale] using componentPProjector_le_scaled ξ ρ δ n
  have h1 : P * (Q * Xi * Q) * P ≤ P * (((qScale : ℝ) : ℂ) • Q) * P :=
    sandwich_mono hPherm hQc
  have h2 : P * (((qScale : ℝ) : ℂ) • Q) * P =
      ((qScale : ℝ) : ℂ) • (P * Q * P) := by
    calc
      P * (((qScale : ℝ) : ℂ) • Q) * P =
          (((qScale : ℝ) : ℂ) • (P * Q)) * P := by rw [Matrix.mul_smul]
      _ = ((qScale : ℝ) : ℂ) • (P * Q * P) := by rw [Matrix.smul_mul]
  have hPQP : P * Q * P ≤ P := by
    calc
      P * Q * P ≤ P * 1 * P := sandwich_le_one_mul hPherm hQle
      _ = P := by rw [Matrix.mul_one, hPidem]
  have h3 : ((qScale : ℝ) : ℂ) • (P * Q * P) ≤ ((qScale : ℝ) : ℂ) • P :=
    cMatrix_ofReal_smul_le_smul hqpos hPQP
  have h4 : ((qScale : ℝ) : ℂ) • P ≤
      ((qScale : ℝ) : ℂ) • (((pScale : ℝ) : ℂ) • Xρ) :=
    cMatrix_ofReal_smul_le_smul hqpos hPle
  have h5 : ((qScale : ℝ) : ℂ) • (((pScale : ℝ) : ℂ) • Xρ) =
      ((qScale * pScale : ℝ) : ℂ) • Xρ := by
    rw [smul_smul, ← Complex.ofReal_mul]
  have hscale_eq : qScale * pScale =
      (2 : ℝ) ^ ((n : ℝ) *
        (spectralLogLikelihood ξ ρ - ξ.vonNeumann + 2 * δ)) := by
    unfold qScale pScale
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hscale_le : qScale * pScale ≤ (2 : ℝ) ^ ((n : ℝ) * rate) := by
    rw [hscale_eq]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg n)
  have h6 : ((qScale * pScale : ℝ) : ℂ) • Xρ ≤
      (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • Xρ :=
    scalar_smul_le_smul_of_posSemidef (entryTensorPow_state_posSemidef ρ n) hscale_le
  calc
    prescribedComponentFin ξ ρ δ n = P * (Q * Xi * Q) * P := by
      unfold prescribedComponentFin
      change P * Q * Xi * Q * P = P * (Q * Xi * Q) * P
      noncomm_ring
    _ ≤ P * (((qScale : ℝ) : ℂ) • Q) * P := h1
    _ = ((qScale : ℝ) : ℂ) • (P * Q * P) := h2
    _ ≤ ((qScale : ℝ) : ℂ) • P := h3
    _ ≤ ((qScale : ℝ) : ℂ) • (((pScale : ℝ) : ℂ) • Xρ) := h4
    _ = ((qScale * pScale : ℝ) : ℂ) • Xρ := h5
    _ ≤ (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • Xρ := h6

end ComponentTraceConvergence

/-! ## Purification estimate and Schatten-1 convergence -/

section PurificationConvergence

variable {a : Type u} [Fintype a] [DecidableEq a]

private lemma ampNormSq_star {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    ampNormSq (star v) = ampNormSq v := by
  unfold ampNormSq
  apply Finset.sum_congr rfl
  intro i _
  simp

private lemma ampNorm_star {κ : Type*} [Fintype κ] (v : κ → ℂ) :
    ampNorm (star v) = ampNorm v := by
  rw [ampNorm, ampNorm, ampNormSq_star]

private lemma traceNorm_vecMulVec_star_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u w : κ → ℂ) :
    traceNorm (Matrix.vecMulVec u (fun i => star (w i))) ≤ ampNorm u * ampNorm w := by
  classical
  let A : CMatrix κ := Matrix.vecMulVec u (fun i => star (w i))
  obtain ⟨U, hU⟩ := traceNorm_variational_exists_unitary_abs_trace A
  have hUunit : (U : CMatrix κ) * star (U : CMatrix κ) = 1 :=
    Unitary.coe_mul_star_self U
  let z : κ → ℂ := fun i => ∑ j : κ, (U : CMatrix κ) j i * star (w j)
  have htrace : (A * (U : CMatrix κ)).trace = ∑ i : κ, u i * z i := by
    rw [Matrix.trace]
    simp only [Matrix.diag]
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mul_apply]
    calc
      (∑ j : κ, A i j * (U : CMatrix κ) j i)
          = ∑ j : κ, u i * (star (w j) * (U : CMatrix κ) j i) := by
              apply Finset.sum_congr rfl
              intro j _
              simp [A, Matrix.vecMulVec_apply, mul_assoc]
      _ = u i * ∑ j : κ, (U : CMatrix κ) j i * star (w j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro j _
              ring
      _ = u i * z i := rfl
  have hcs : Complex.abs (∑ i : κ, u i * z i) ≤ ampNorm u * ampNorm z := by
    let x : EuclideanSpace ℂ κ := WithLp.toLp 2 (star u)
    let y : EuclideanSpace ℂ κ := WithLp.toLp 2 z
    have hinner : inner ℂ x y = ∑ i : κ, u i * z i := by
      dsimp [x, y]
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [dotProduct, mul_comm]
    have hxnorm : ‖x‖ = ampNorm u := by
      dsimp [x]
      rw [← ampNorm_eq_norm (star u), ampNorm_star]
    have hynorm : ‖y‖ = ampNorm z := by
      dsimp [y]
      rw [ampNorm_eq_norm]
    calc
      Complex.abs (∑ i : κ, u i * z i) = Complex.abs (inner ℂ x y) := by rw [hinner]
      _ = ‖inner ℂ x y‖ := rfl
      _ ≤ ‖x‖ * ‖y‖ := norm_inner_le_norm (𝕜 := ℂ) x y
      _ = ampNorm u * ampNorm z := by rw [hxnorm, hynorm]
  have hznorm : ampNorm z = ampNorm w := by
    have hU2 : star (star (U : CMatrix κ)) * star (U : CMatrix κ) = 1 := by
      simp
    have hz_eq : (star (U : CMatrix κ)).mulVec w = star z := by
      funext i
      simp [z, Matrix.mulVec, dotProduct,
        star_sum, star_mul, mul_comm]
    have h := ampNormSq_mulVec_unitary (U := star (U : CMatrix κ)) hU2 w
    rw [hz_eq, ampNormSq_star] at h
    rw [ampNorm, ampNorm, h]
  calc
    traceNorm A = Complex.abs ((A * (U : CMatrix κ)).trace) := hU.symm
    _ = Complex.abs (∑ i : κ, u i * z i) := by rw [htrace]
    _ ≤ ampNorm u * ampNorm z := hcs
    _ = ampNorm u * ampNorm w := by rw [hznorm]

private lemma traceNorm_rankOne_sub_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (u v : κ → ℂ) :
    traceNorm (rankOneMatrix u - rankOneMatrix v) ≤
      (ampNorm u + ampNorm v) * ampNorm (u - v) := by
  have hdecomp : rankOneMatrix u - rankOneMatrix v =
      Matrix.vecMulVec u (fun i => star (u i - v i)) +
        Matrix.vecMulVec (u - v) (fun i => star (v i)) := by
    ext i j
    simp only [rankOneMatrix, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.add_apply,
      Pi.sub_apply, star_sub]
    ring
  rw [hdecomp]
  have htri := traceNorm_add_le
    (Matrix.vecMulVec u (fun i => star (u i - v i)))
    (Matrix.vecMulVec (u - v) (fun i => star (v i)))
  have h1 := traceNorm_vecMulVec_star_le u (u - v)
  have h2 := traceNorm_vecMulVec_star_le (u - v) v
  calc
    traceNorm (Matrix.vecMulVec u (fun i => star (u i - v i)) +
        Matrix.vecMulVec (u - v) (fun i => star (v i)))
        ≤ traceNorm (Matrix.vecMulVec u (fun i => star (u i - v i))) +
          traceNorm (Matrix.vecMulVec (u - v) (fun i => star (v i))) := htri
    _ ≤ ampNorm u * ampNorm (u - v) + ampNorm (u - v) * ampNorm v := add_le_add h1 h2
    _ = (ampNorm u + ampNorm v) * ampNorm (u - v) := by ring

/-- Explicit purification of the entrywise tensor power `entryTensorPow ρ.matrix n`. -/
def tensorPowerPurification (ρ : State a) (n : ℕ) :
    Prod (Fin n → a) (Fin n → a) → ℂ :=
  fun p => ((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (p.1 t)) : ℝ) : ℂ) *
    entryTensorPow (stateEigenUnitary ρ : CMatrix a) n p.2 p.1

theorem ampNormSq_tensorPowerPurification (ρ : State a) (n : ℕ) :
    ampNormSq (tensorPowerPurification ρ n) = 1 := by
  classical
  let U : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ρ : CMatrix a) n
  have hU : star U * U = 1 :=
    entryTensorPow_star_mul (stateEigenUnitary_star_mul ρ) n
  have hrow : ∀ r : Fin n → a,
      ∑ x : Fin n → a, Complex.normSq
        (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) * U x r) =
      ∏ t : Fin n, stateEigenvalues ρ (r t) := by
    intro r
    let dp : ℝ := ∏ t : Fin n, stateEigenvalues ρ (r t)
    have hdp : 0 ≤ dp := Finset.prod_nonneg fun t _ => stateEigenvalues_nonneg ρ (r t)
    have hcol : ∑ x : Fin n → a, Complex.normSq (U x r) = 1 := by
      have h := ampNormSq_mulVec_unitary (U := U) hU (Pi.single r (1 : ℂ))
      have hL : ampNormSq (U.mulVec (Pi.single r (1 : ℂ))) =
          ∑ x : Fin n → a, Complex.normSq (U x r) := by
        unfold ampNormSq
        apply Finset.sum_congr rfl
        intro x _
        congr 1
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      have hR : ampNormSq (Pi.single r (1 : ℂ)) = 1 := by
        unfold ampNormSq
        rw [Finset.sum_eq_single r]
        · simp
        · intro j _ hjr
          simp [hjr]
        · intro hr
          exact absurd (Finset.mem_univ r) hr
      rwa [hL, hR] at h
    calc
      ∑ x : Fin n → a, Complex.normSq (((Real.sqrt dp : ℝ) : ℂ) * U x r)
          = ∑ x : Fin n → a, Complex.normSq ((Real.sqrt dp : ℝ) : ℂ) *
              Complex.normSq (U x r) := by
              apply Finset.sum_congr rfl
              intro x _
              rw [Complex.normSq_mul]
      _ = Complex.normSq ((Real.sqrt dp : ℝ) : ℂ) *
            ∑ x : Fin n → a, Complex.normSq (U x r) := by
              rw [Finset.mul_sum]
      _ = dp * 1 := by
              rw [hcol, Complex.normSq_ofReal, Real.mul_self_sqrt hdp]
      _ = dp := by ring
  unfold ampNormSq tensorPowerPurification
  rw [Fintype.sum_prod_type]
  calc
    (∑ r : Fin n → a, ∑ x : Fin n → a,
        Complex.normSq (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) *
          entryTensorPow (stateEigenUnitary ρ : CMatrix a) n x r))
        = ∑ r : Fin n → a, ∏ t : Fin n, stateEigenvalues ρ (r t) := by
          apply Finset.sum_congr rfl
          intro r _
          exact hrow r
    _ = 1 := by
          simpa only [seqWeight] using sum_seqWeight (w := stateEigenvalues ρ)
            (stateEigenvalues_sum ρ) n

theorem partialTraceA_rankOne_tensorPowerPurification (ρ : State a) (n : ℕ) :
    partialTraceA (rankOneMatrix (tensorPowerPurification ρ n)) =
      entryTensorPow ρ.matrix n := by
  classical
  rw [tensorPower_entryTensorPow ρ n]
  ext i j
  let U : CMatrix (Fin n → a) := entryTensorPow (stateEigenUnitary ρ : CMatrix a) n
  let D : CMatrix (Fin n → a) := Matrix.diagonal (fun x : Fin n → a =>
    ((∏ t : Fin n, stateEigenvalues ρ (x t) : ℝ) : ℂ))
  have hRHS : (U * D * star U) i j =
      ∑ r : Fin n → a, U i r * ((∏ t : Fin n, stateEigenvalues ρ (r t) : ℝ) : ℂ) *
        star (U j r) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro r _
    rw [Matrix.mul_diagonal]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply]
  change partialTraceA (rankOneMatrix (tensorPowerPurification ρ n)) i j = (U * D * star U) i j
  rw [hRHS]
  simp only [partialTraceA, rankOneMatrix_apply, tensorPowerPurification]
  apply Finset.sum_congr rfl
  intro r _
  have hdp : 0 ≤ ∏ t : Fin n, stateEigenvalues ρ (r t) :=
    Finset.prod_nonneg fun t _ => stateEigenvalues_nonneg ρ (r t)
  have hsqrt_star :
      star (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ)) =
        ((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) := by
    simp
  have hsq :
      ((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) *
        ((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) =
      ((∏ t : Fin n, stateEigenvalues ρ (r t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdp]
  change (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) * U i r) *
      star (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) * U j r) =
    U i r * ((∏ t : Fin n, stateEigenvalues ρ (r t) : ℝ) : ℂ) * star (U j r)
  calc
    (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) * U i r) *
      star (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) * U j r)
        = (((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ) *
            ((Real.sqrt (∏ t : Fin n, stateEigenvalues ρ (r t)) : ℝ) : ℂ)) *
            (U i r * star (U j r)) := by
          rw [star_mul, hsqrt_star]
          ring
    _ = ((∏ t : Fin n, stateEigenvalues ρ (r t) : ℝ) : ℂ) *
          (U i r * star (U j r)) := by
          rw [hsq]
    _ = U i r * ((∏ t : Fin n, stateEigenvalues ρ (r t) : ℝ) : ℂ) * star (U j r) := by
          ring

theorem partialTraceA_rankOne_phi (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    partialTraceA (rankOneMatrix (applyTarget
      (componentPProjector ξ ρ δ n * componentQProjector ξ δ n)
      (tensorPowerPurification ξ n))) =
      prescribedComponentFin ξ ρ δ n := by
  rw [partialTraceA_rankOne_applyTarget,
    partialTraceA_rankOne_tensorPowerPurification]
  have hP : star (componentPProjector ξ ρ δ n) = componentPProjector ξ ρ δ n :=
    star_eq_of_isHermitian (componentPProjector_isHermitian ξ ρ δ n)
  have hQ : star (componentQProjector ξ δ n) = componentQProjector ξ δ n :=
    star_eq_of_isHermitian (componentQProjector_isHermitian ξ δ n)
  rw [star_mul, hP, hQ]
  unfold prescribedComponentFin
  noncomm_ring

private lemma ampNormSq_applyTarget_one_sub_eq {R A : Type*} [Fintype R] [Fintype A]
    [DecidableEq R] [DecidableEq A]
    (M : CMatrix A) (hMherm : M.IsHermitian) (hMidem : M * M = M)
    (v : Prod R A → ℂ) (X : CMatrix A)
    (hX : partialTraceA (rankOneMatrix v) = X) (hXtr : X.trace.re = 1) :
    ampNormSq (applyTarget (1 - M) v) = 1 - ((X * M).trace).re := by
  rw [ampNormSq_applyTarget_eq_trace, hX]
  have h1mstar : star (1 - M) = 1 - M :=
    star_eq_of_isHermitian (Matrix.isHermitian_one.sub hMherm)
  rw [h1mstar]
  have hsq : (1 - M) * (1 - M) = 1 - M := by
    calc
      (1 - M) * (1 - M) = 1 - M - M + M * M := by noncomm_ring
      _ = 1 - M := by rw [hMidem]; abel
  have hcyc : ((1 - M) * X * (1 - M)).trace = (X * (1 - M)).trace := by
    rw [Matrix.trace_mul_cycle (1 - M) X (1 - M), hsq,
      Matrix.trace_mul_comm (1 - M) X]
  rw [hcyc]
  have hsub : (X * (1 - M)).trace = X.trace - (X * M).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
  rw [hsub, Complex.sub_re, hXtr]

theorem traceNorm_prescribedComponentFin_sub_le
    (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    traceNorm (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n) ≤
      2 * (Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
            componentPProjector ξ ρ δ n).trace).re) +
          Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
            componentQProjector ξ δ n).trace).re)) := by
  classical
  let Ψ := tensorPowerPurification ξ n
  let P := componentPProjector ξ ρ δ n
  let Q := componentQProjector ξ δ n
  let Xi := entryTensorPow ξ.matrix n
  let Φ := applyTarget (P * Q) Ψ
  have hPherm : P.IsHermitian := componentPProjector_isHermitian ξ ρ δ n
  have hPidem : P * P = P := componentPProjector_idempotent ξ ρ δ n
  have hQherm : Q.IsHermitian := componentQProjector_isHermitian ξ δ n
  have hQidem : Q * Q = Q := componentQProjector_idempotent ξ δ n
  have hpartialΨ : partialTraceA (rankOneMatrix Ψ) = Xi :=
    partialTraceA_rankOne_tensorPowerPurification ξ n
  have hpartialΦ : partialTraceA (rankOneMatrix Φ) = prescribedComponentFin ξ ρ δ n :=
    partialTraceA_rankOne_phi ξ ρ δ n
  have hΦeq : Φ = applyTarget P (applyTarget Q Ψ) := by
    dsimp [Φ]
    exact applyTarget_mul P Q Ψ
  have hΨnorm : ampNorm Ψ = 1 := by
    rw [ampNorm, ampNormSq_tensorPowerPurification ξ n]
    simp
  have hΦnorm_le : ampNorm Φ ≤ 1 := by
    have hproj1 : ampNormSq Φ ≤ ampNormSq (applyTarget Q Ψ) := by
      rw [hΦeq]
      exact ampNormSq_applyTarget_projection_le hPherm hPidem _
    have hproj2 : ampNormSq (applyTarget Q Ψ) ≤ ampNormSq Ψ :=
      ampNormSq_applyTarget_projection_le hQherm hQidem Ψ
    have hle : ampNormSq Φ ≤ ampNormSq Ψ := hproj1.trans hproj2
    rw [ampNormSq_tensorPowerPurification ξ n] at hle
    rw [ampNorm]
    calc
      Real.sqrt (ampNormSq Φ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  have hdiff : Ψ - Φ = applyTarget ((1 - P) + P * (1 - Q)) Ψ := by
    have h1 : Ψ - Φ = applyTarget (1 : CMatrix (Fin n → a)) Ψ - applyTarget (P * Q) Ψ := by
      rw [applyTarget_one]
    rw [h1, ← applyTarget_sub]
    congr 1
    noncomm_ring
  have htriangle : ampNorm (Ψ - Φ) ≤
      ampNorm (applyTarget (1 - P) Ψ) + ampNorm (applyTarget (P * (1 - Q)) Ψ) := by
    rw [hdiff, applyTarget_add]
    exact ampNorm_add_le _ _
  have hprojQ : ampNorm (applyTarget (P * (1 - Q)) Ψ) ≤
      ampNorm (applyTarget (1 - Q) Ψ) := by
    rw [applyTarget_mul]
    rw [ampNorm, ampNorm]
    exact Real.sqrt_le_sqrt
      (ampNormSq_applyTarget_projection_le hPherm hPidem (applyTarget (1 - Q) Ψ))
  have hPsq : ampNormSq (applyTarget (1 - P) Ψ) =
      1 - ((Xi * P).trace).re :=
    ampNormSq_applyTarget_one_sub_eq P hPherm hPidem Ψ Xi hpartialΨ
      (entryTensorPow_state_trace_re ξ n)
  have hQsq : ampNormSq (applyTarget (1 - Q) Ψ) =
      1 - ((Xi * Q).trace).re :=
    ampNormSq_applyTarget_one_sub_eq Q hQherm hQidem Ψ Xi hpartialΨ
      (entryTensorPow_state_trace_re ξ n)
  have hdev : ampNorm (Ψ - Φ) ≤
      Real.sqrt (1 - ((Xi * P).trace).re) +
        Real.sqrt (1 - ((Xi * Q).trace).re) := by
    calc
      ampNorm (Ψ - Φ)
          ≤ ampNorm (applyTarget (1 - P) Ψ) +
              ampNorm (applyTarget (P * (1 - Q)) Ψ) := htriangle
      _ ≤ ampNorm (applyTarget (1 - P) Ψ) +
              ampNorm (applyTarget (1 - Q) Ψ) := by linarith [hprojQ]
      _ = Real.sqrt (ampNormSq (applyTarget (1 - P) Ψ)) +
            Real.sqrt (ampNormSq (applyTarget (1 - Q) Ψ)) := rfl
      _ = Real.sqrt (1 - ((Xi * P).trace).re) +
            Real.sqrt (1 - ((Xi * Q).trace).re) := by rw [hPsq, hQsq]
  have hdev_phi : ampNorm (Φ - Ψ) ≤
      Real.sqrt (1 - ((Xi * P).trace).re) +
        Real.sqrt (1 - ((Xi * Q).trace).re) := by
    have hneg : Φ - Ψ = -(Ψ - Φ) := by abel
    rw [hneg, ampNorm_neg]
    exact hdev
  have htrace_sub : prescribedComponentFin ξ ρ δ n - Xi =
      partialTraceA (rankOneMatrix Φ - rankOneMatrix Ψ) := by
    rw [partialTraceA_sub, hpartialΦ, hpartialΨ]
  calc
    traceNorm (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n)
        = traceNorm (partialTraceA (rankOneMatrix Φ - rankOneMatrix Ψ)) := by
            rw [htrace_sub]
    _ ≤ traceNorm (rankOneMatrix Φ - rankOneMatrix Ψ) :=
          traceNorm_partialTraceA_le_matrix _
    _ ≤ (ampNorm Φ + ampNorm Ψ) * ampNorm (Φ - Ψ) :=
          traceNorm_rankOne_sub_le Φ Ψ
    _ ≤ (1 + 1) * ampNorm (Φ - Ψ) := by
          apply mul_le_mul_of_nonneg_right _ (ampNorm_nonneg _)
          exact add_le_add hΦnorm_le (le_of_eq hΨnorm)
    _ = 2 * ampNorm (Φ - Ψ) := by norm_num
    _ ≤ 2 * (Real.sqrt (1 - ((Xi * P).trace).re) +
              Real.sqrt (1 - ((Xi * Q).trace).re)) := by
          apply mul_le_mul_of_nonneg_left hdev_phi (by norm_num)

theorem tendsto_traceNorm_prescribedComponentFin_sub
    (ξ ρ : State a) (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      traceNorm (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n))
      atTop (𝓝 0) := by
  have hP := tendsto_trace_entryTensorPow_mul_componentPProjector_re ξ ρ hSupp hδ
  have hQ := tendsto_trace_entryTensorPow_mul_componentQProjector_re ξ hδ
  have hP1 : Tendsto (fun n : ℕ =>
      1 - ((entryTensorPow ξ.matrix n * componentPProjector ξ ρ δ n).trace).re)
      atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) -
        ((entryTensorPow ξ.matrix n * componentPProjector ξ ρ δ n).trace).re)
        atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hP
    simpa using h
  have hQ1 : Tendsto (fun n : ℕ =>
      1 - ((entryTensorPow ξ.matrix n * componentQProjector ξ δ n).trace).re)
      atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) -
        ((entryTensorPow ξ.matrix n * componentQProjector ξ δ n).trace).re)
        atTop (𝓝 (1 - 1)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hQ
    simpa using h
  have hsqrtP : Tendsto (fun n : ℕ =>
      Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
        componentPProjector ξ ρ δ n).trace).re)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hP1
    simpa [Function.comp_def] using h
  have hsqrtQ : Tendsto (fun n : ℕ =>
      Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
        componentQProjector ξ δ n).trace).re)) atTop (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hQ1
    simpa [Function.comp_def] using h
  have hupper : Tendsto (fun n : ℕ =>
      2 * (Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
          componentPProjector ξ ρ δ n).trace).re) +
        Real.sqrt (1 - ((entryTensorPow ξ.matrix n *
          componentQProjector ξ δ n).trace).re))) atTop (𝓝 0) := by
    have h := (hsqrtP.add hsqrtQ).const_mul (2 : ℝ)
    simpa using h
  refine squeeze_zero' ?_ ?_ hupper
  · exact Eventually.of_forall fun n => traceNorm_nonneg _
  · exact Eventually.of_forall fun n => traceNorm_prescribedComponentFin_sub_le ξ ρ δ n

end PurificationConvergence

/-! ## Transport to the nested tensor power and the main theorem -/

section TransportAndMain

variable {a : Type u} [Fintype a] [DecidableEq a]

private lemma matReindex_smul {ι κ : Type*} (e : ι ≃ κ) (c : ℂ) (M : CMatrix ι) :
    WireFam.matReindex e (c • M) = c • WireFam.matReindex e M := by
  ext k k'
  simp [WireFam.matReindex_apply, Matrix.smul_apply]

private lemma traceNorm_matReindex_symm {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (M : CMatrix κ) :
    traceNorm ((WireFam.matReindex e).symm M) = traceNorm M := by
  rw [WireFam.matReindex_symm]
  have h : WireFam.matReindex e.symm M = M.submatrix e e := by
    ext i j
    rfl
  rw [h]
  exact traceNorm_submatrix_equiv e M

theorem matReindex_tensorPower_matrix (ρ : State a) (n : ℕ) :
    WireFam.matReindex (tensorPowerEquiv (a := a) n) (ρ.tensorPower n).matrix =
      entryTensorPow ρ.matrix n := by
  have hmat : (ρ.tensorPower n).matrix = TensorPower.tensorPowMatrix ρ.matrix n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        rw [State.tensorPower_succ]
        change Matrix.kronecker ρ.matrix (ρ.tensorPower n).matrix =
          TensorPower.tensorPowMatrix ρ.matrix (n + 1)
        rw [TensorPower.tensorPowMatrix_succ, ih]
        rfl
  rw [hmat]
  exact TensorPower.matReindex_tensorPowerEquiv_tensorPowMatrix ρ.matrix n

theorem prescribedComponent_posSemidef (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (prescribedComponent ξ ρ δ n).PosSemidef := by
  have h := WireFam.matReindex_posSemidef (tensorPowerEquiv (a := a) n).symm
    (prescribedComponentFin_posSemidef ξ ρ δ n)
  simpa [prescribedComponent, WireFam.matReindex_symm] using h

theorem prescribedComponent_le_scaled (ξ ρ : State a) {δ rate : ℝ}
    (hgap : spectralLogLikelihood ξ ρ - ξ.vonNeumann + 2 * δ ≤ rate) (n : ℕ) :
    prescribedComponent ξ ρ δ n ≤
      (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • (ρ.tensorPower n).matrix := by
  let e := tensorPowerEquiv (a := a) n
  rw [Matrix.le_iff]
  have hB : WireFam.matReindex e
      ((((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • (ρ.tensorPower n).matrix) =
      (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • entryTensorPow ρ.matrix n := by
    rw [matReindex_smul, matReindex_tensorPower_matrix ρ n]
  have hA : WireFam.matReindex e (prescribedComponent ξ ρ δ n) =
      prescribedComponentFin ξ ρ δ n := by
    unfold prescribedComponent
    rw [WireFam.matReindex_symm]
    exact WireFam.matReindex_matReindex_symm e (prescribedComponentFin ξ ρ δ n)
  have hmap : (WireFam.matReindex e
      (((((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • (ρ.tensorPower n).matrix) -
        prescribedComponent ξ ρ δ n)).PosSemidef := by
    rw [WireFam.matReindex_sub, hB, hA]
    exact Matrix.le_iff.mp (prescribedComponentFin_le_scaled_entry ξ ρ hgap n)
  exact (WireFam.matReindex_posSemidef_iff e _).mp hmap

theorem prescribedComponent_trace_re_le_one (ξ ρ : State a) (δ : ℝ) (n : ℕ) :
    (prescribedComponent ξ ρ δ n).trace.re ≤ 1 := by
  have htr : (prescribedComponent ξ ρ δ n).trace =
      (prescribedComponentFin ξ ρ δ n).trace := by
    unfold prescribedComponent
    rw [WireFam.matReindex_symm]
    exact WireFam.matReindex_trace (tensorPowerEquiv (a := a) n).symm
      (prescribedComponentFin ξ ρ δ n)
  rw [htr]
  exact prescribedComponentFin_trace_re_le_one ξ ρ δ n

theorem tendsto_traceNorm_prescribedComponent_sub
    (ξ ρ : State a) (hSupp : Matrix.Supports ξ.matrix ρ.matrix) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ =>
      traceNorm (prescribedComponent ξ ρ δ n - (ξ.tensorPower n).matrix))
      atTop (𝓝 0) := by
  have hfin := tendsto_traceNorm_prescribedComponentFin_sub ξ ρ hSupp hδ
  refine hfin.congr' (Eventually.of_forall fun n => ?_)
  let e := tensorPowerEquiv (a := a) n
  have hsub : prescribedComponent ξ ρ δ n - (ξ.tensorPower n).matrix =
      (WireFam.matReindex e).symm
        (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n) := by
    unfold prescribedComponent
    rw [WireFam.matReindex_symm]
    rw [WireFam.matReindex_sub]
    congr 2
    rw [← matReindex_tensorPower_matrix ξ n]
    exact (WireFam.matReindex_symm_matReindex e (ξ.tensorPower n).matrix).symm
  dsimp only
  rw [hsub]
  exact (traceNorm_matReindex_symm e
    (prescribedComponentFin ξ ρ δ n - entryTensorPow ξ.matrix n)).symm

theorem relativeEntropyPSDReferenceTraceLogFinite_eq_spectral
    (ξ ρ : State a) (hSupp : Matrix.Supports ξ.matrix ρ.matrix) :
    State.relativeEntropyPSDReferenceTraceLogFinite ξ ρ.matrix ρ.pos hSupp =
      spectralLogLikelihood ξ ρ - ξ.vonNeumann := by
  classical
  let U : CMatrix a := stateEigenUnitary ξ
  let V : CMatrix a := stateEigenUnitary ρ
  let p : a → ℝ := stateEigenvalues ξ
  let q : a → ℝ := stateEigenvalues ρ
  let f : ℝ → ℝ := fun x => if x = 0 then 0 else Real.log x
  have hEntropy :=
    State.relativeEntropyTraceLog_vonNeumann_psdSupportCompressedState_eq ξ ρ.pos hSupp
  have hTrace :=
    State.relativeEntropyTraceLog_trace_mul_psdSupportLog_eq_trace_mul_cfc_logZero
      ξ ρ.pos hSupp
  have hD : State.relativeEntropyPSDReferenceTraceLogFinite ξ ρ.matrix ρ.pos hSupp =
      -ξ.vonNeumann -
        ((ξ.matrix * cfc f ρ.matrix).trace.re / Real.log 2) := by
    unfold State.relativeEntropyPSDReferenceTraceLogFinite
    dsimp only
    rw [hEntropy]
    have hmat : (psdSupportCompressedState ξ ρ.pos hSupp).matrix =
        psdSupportCompress ρ.matrix ρ.pos ξ.matrix := rfl
    rw [hmat, hTrace]
  have hξspec : ξ.matrix = U * Matrix.diagonal (fun i => (p i : ℂ)) * star U := by
    simpa [U, p] using state_spectral_decomposition ξ
  have hρspec : ρ.matrix = V * Matrix.diagonal (fun i => (q i : ℂ)) * star V := by
    simpa [V, q] using state_spectral_decomposition ρ
  have hcfc : cfc f ρ.matrix =
      V * Matrix.diagonal (fun i => (f (q i) : ℂ)) * star V := by
    rw [hρspec]
    exact cfc_unitary_conj_diagonal_ofReal (stateEigenUnitary ρ) q f
  have htrace_re : ((ξ.matrix * cfc f ρ.matrix).trace).re =
      ∑ j : a, spectralOverlapWeight ξ ρ j * f (q j) := by
    rw [hξspec, hcfc,
      trace_conj_diag_mul_conj_diag_re U V p (fun j => f (q j))]
    unfold spectralOverlapWeight
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hflog : ∀ x : ℝ, f x / Real.log 2 = log2 x := by
    intro x
    unfold f log2
    by_cases hx : x = 0 <;> simp [hx]
  have htrace_div : ((ξ.matrix * cfc f ρ.matrix).trace.re / Real.log 2) =
      ∑ j : a, spectralOverlapWeight ξ ρ j * log2 (q j) := by
    rw [htrace_re, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_div_assoc, hflog (q j)]
  have hneg : -((ξ.matrix * cfc f ρ.matrix).trace.re / Real.log 2) =
      spectralLogLikelihood ξ ρ := by
    rw [htrace_div]
    unfold spectralLogLikelihood negLog2
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hD]
  calc
    -ξ.vonNeumann - ((ξ.matrix * cfc f ρ.matrix).trace.re / Real.log 2)
        = -ξ.vonNeumann + (-((ξ.matrix * cfc f ρ.matrix).trace.re / Real.log 2)) := by
          ring
    _ = spectralLogLikelihood ξ ρ - ξ.vonNeumann := by rw [hneg]; ring

theorem relativeEntropyPSDReferenceTraceLogFinite_self (ρ : State a) :
    State.relativeEntropyPSDReferenceTraceLogFinite ρ ρ.matrix ρ.pos
      (Matrix.Supports.refl ρ.matrix) = 0 := by
  rw [relativeEntropyPSDReferenceTraceLogFinite_eq_spectral ρ ρ (Matrix.Supports.refl _),
    spectralLogLikelihood_self]
  ring

theorem relativeEntropy_self (ρ : State a) :
    ρ.relativeEntropy ρ = (0 : EReal) := by
  rw [State.relativeEntropy_eq_coe_of_supports ρ ρ (Matrix.Supports.refl _),
    relativeEntropyPSDReferenceTraceLogFinite_self]
  simp

theorem exists_prescribedComponent_sequence
    (ξ ρ : State a) {D : ℝ} (hD : ξ.relativeEntropy ρ = (D : EReal))
    {rate : ℝ} (hrate : D < rate) :
    ∃ T : ∀ n : ℕ, CMatrix (TensorPower a n),
      (∀ n, (T n).PosSemidef) ∧
      (∀ n, (T n) ≤ (((2 : ℝ) ^ ((n : ℝ) * rate) : ℝ) : ℂ) • (ρ.tensorPower n).matrix) ∧
      (∀ n, (T n).trace.re ≤ 1) ∧
      Tendsto (fun n : ℕ => traceNorm (T n - (ξ.tensorPower n).matrix)) atTop (𝓝 0) := by
  classical
  have hSupp : Matrix.Supports ξ.matrix ρ.matrix := by
    by_contra h
    rw [State.relativeEntropy_eq_top_of_not_supports ξ ρ h] at hD
    exact EReal.top_ne_coe D hD
  have hDval : State.relativeEntropyPSDReferenceTraceLogFinite ξ ρ.matrix ρ.pos hSupp = D := by
    have hcoe := State.relativeEntropy_eq_coe_of_supports ξ ρ hSupp
    have hEq : (State.relativeEntropyPSDReferenceTraceLogFinite ξ ρ.matrix ρ.pos hSupp : EReal) =
        (D : EReal) := by
      rw [← hcoe]
      exact hD
    exact EReal.coe_injective hEq
  have hDspec : spectralLogLikelihood ξ ρ - ξ.vonNeumann = D := by
    rw [← relativeEntropyPSDReferenceTraceLogFinite_eq_spectral ξ ρ hSupp, hDval]
  let δ : ℝ := (rate - D) / 3
  have hδ : 0 < δ := by
    unfold δ
    linarith
  have hgap : spectralLogLikelihood ξ ρ - ξ.vonNeumann + 2 * δ ≤ rate := by
    rw [hDspec]
    unfold δ
    linarith
  refine ⟨fun n => prescribedComponent ξ ρ δ n, ?_, ?_, ?_, ?_⟩
  · intro n
    exact prescribedComponent_posSemidef ξ ρ δ n
  · intro n
    exact prescribedComponent_le_scaled ξ ρ hgap n
  · intro n
    exact prescribedComponent_trace_re_le_one ξ ρ δ n
  · exact tendsto_traceNorm_prescribedComponent_sub ξ ρ hSupp hδ

end TransportAndMain

end

end Decoupling.Information
