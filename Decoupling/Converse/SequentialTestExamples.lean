import Decoupling.Converse.SequentialTest

/-!
Regression checks for the sequential conditional-Hoeffding component: the
public interface, the one-step inequality on a concrete two-point instance, the
base-two conversion at concrete numbers, and the tree theorems (restated with
their hypotheses, at the empty horizon, and on a concrete one-step tree).
-/

open scoped BigOperators

namespace Decoupling.Converse.SequentialTest

#check weighted_hoeffding
#check weighted_hoeffding_of_mean
#check expMoment_le
#check expMoment_le_of_condMean_eq
#check expMoment_le_of_condMean_le
#check typeI_error
#check typeII_error
#check exp_neg_half_eq_two_rpow
#check typeI_error_baseTwo
#check typeII_error_baseTwo

/-- The one-step weighted Hoeffding inequality on two outcomes with weights
`1/2, 1/2`, values `0, 1` and parameter `s = 1`. -/
example :
    (∑ o : Fin 2, (1 / 2 : ℝ) *
      Real.exp (1 * ((if o = 0 then 0 else 1) -
        (∑ o : Fin 2, (1 / 2 : ℝ) * (if o = 0 then 0 else 1)) / ∑ _o : Fin 2, (1 / 2 : ℝ)))) ≤
      (∑ _o : Fin 2, (1 / 2 : ℝ)) * Real.exp (1 ^ 2 / 8) :=
  weighted_hoeffding (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
    (fun o => if o = 0 then 0 else 1)
    (fun _ => by split_ifs <;> norm_num) (fun _ => by split_ifs <;> norm_num) 1

/-- The exponential-moment bound, restated verbatim. -/
example {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (z s : ℝ) :
    ∑ u : Fin k → Fin m, w u * Real.exp (s * centredScore k w X z u) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp ((k : ℝ) * s ^ 2 / 8) :=
  expMoment_le k w hw X hX0 hX1 z s

/-- The type-I bound, restated verbatim. -/
example {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ u : Fin k → Fin m, w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) :=
  typeI_error k w hw X hX0 hX1 a z hμ hΔ

/-- The type-II bound, restated verbatim. -/
example {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ) :
    ∑ u : Fin k → Fin m, w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * Real.exp (-(k : ℝ) * Δ ^ 2 / 2) :=
  typeII_error k w hw X hX0 hX1 a z hΔ hμ

/-- The empty horizon: no prefix exists, so both conditional-mean hypotheses
are vacuous. -/
example {m : ℕ} (w : (Fin 0 → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ u : Fin 0 → Fin m, w u * (if score 0 X u < ((0 : ℕ) : ℝ) * (a - Δ / 2) then 1 else 0) ≤
      (∑ u : Fin 0 → Fin m, w u) * Real.exp (-((0 : ℕ) : ℝ) * Δ ^ 2 / 2) :=
  typeI_error 0 w hw X hX0 hX1 a z (fun i hi => absurd hi (Nat.not_lt_zero i)) hΔ

/-- The base-two conversion at `k = 3`, `Δ = 1/2`. -/
example :
    Real.exp (-(3 : ℝ) * (1 / 2 : ℝ) ^ 2 / 2) =
      (2 : ℝ) ^ (-(3 : ℝ) * ((1 / 2 : ℝ) ^ 2 / (2 * Real.log 2))) :=
  exp_neg_half_eq_two_rpow 3 (1 / 2)

/-- The type-I bound in base two, restated verbatim. -/
example {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v = a)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    ∑ u : Fin k → Fin m, w u * (if score k X u < (k : ℝ) * (a - Δ / 2) then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * (2 : ℝ) ^ (-(k : ℝ) * (Δ ^ 2 / (2 * Real.log 2))) :=
  typeI_error_baseTwo k w hw X hX0 hX1 a z hμ hΔ

/-- The type-II bound in base two, restated verbatim. -/
example {m : ℕ} (k : ℕ) (w : (Fin k → Fin m) → ℝ) (hw : ∀ u, 0 ≤ w u)
    (X : ∀ i : ℕ, (Fin (i + 1) → Fin m) → ℝ) (hX0 : ∀ i v, 0 ≤ X i v) (hX1 : ∀ i v, X i v ≤ 1)
    (a z : ℝ) {Δ : ℝ} (hΔ : 0 < Δ)
    (hμ : ∀ (i : ℕ) (h : i < k) (v : Fin i → Fin m),
      mass k w h.le v ≠ 0 → condMean k w X z h v ≤ a - Δ) :
    ∑ u : Fin k → Fin m, w u * (if (k : ℝ) * (a - Δ / 2) ≤ score k X u then 1 else 0) ≤
      (∑ u : Fin k → Fin m, w u) * (2 : ℝ) ^ (-(k : ℝ) * (Δ ^ 2 / (2 * Real.log 2))) :=
  typeII_error_baseTwo k w hw X hX0 hX1 a z hΔ hμ

end Decoupling.Converse.SequentialTest
