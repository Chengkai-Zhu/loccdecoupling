import Decoupling.LOCC.GateSimulationLie
import Decoupling.LOCC.SignCorrectionStage

/-!
Regression checks for the quantitative Lie product formula: the public
interface, the generic exponential estimates on matrices, and the main theorem
on concrete instances (`m = 0` and a one-gate qubit example with
`A = B = diag(1, −1)`).
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC

#check norm_exp_sub_sum_le_exp_norm_sub_sum
#check norm_exp_le_exp_norm
#check norm_exp_sub_one_le
#check norm_exp_sub_one_sub_le
#check norm_exp_sub_one_sub_le'
#check norm_expProd_sub_exp_le
#check norm_pow_sub_pow_le
#check conjTranspose_mul_self_le_of_norm_le
#check exists_gateProduct_approx_exp

example {s : Type} [Fintype s] [DecidableEq s] (x : CMatrix s) :
    ‖NormedSpace.exp x‖ ≤ Real.exp ‖x‖ :=
  norm_exp_le_exp_norm x

example {s : Type} [Fintype s] [DecidableEq s] (x : CMatrix s) :
    ‖NormedSpace.exp x - 1‖ ≤ Real.exp ‖x‖ - 1 :=
  norm_exp_sub_one_le x

example {s : Type} [Fintype s] [DecidableEq s] (x : CMatrix s) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ Real.exp ‖x‖ - 1 - ‖x‖ :=
  norm_exp_sub_one_sub_le x

example {s : Type} [Fintype s] [DecidableEq s] (x : CMatrix s) :
    ‖NormedSpace.exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ / 2 :=
  norm_exp_sub_one_sub_le' x

/-- The product formula at a two-element list of generators. -/
example {s : Type} [Fintype s] [DecidableEq s] (x y : CMatrix s) :
    ‖(List.map NormedSpace.exp [x, y]).prod - NormedSpace.exp ([x, y].sum)‖ ≤
      (List.map norm [x, y]).sum ^ 2 * Real.exp (List.map norm [x, y]).sum :=
  norm_expProd_sub_exp_le [x, y]

/-- The telescoping estimate for two matrices of norm at most one. -/
example {s : Type} [Fintype s] [DecidableEq s] (S E : CMatrix s)
    (hS : ‖S‖ ≤ 1) (hE : ‖E‖ ≤ 1) (N : ℕ) :
    ‖S ^ N - E ^ N‖ ≤ (N : ℝ) * 1 ^ (N - 1) * ‖S - E‖ :=
  norm_pow_sub_pow_le S E zero_le_one hS hE N

/-- The operator-norm to Loewner-order bridge. -/
example {s : Type} [Fintype s] [DecidableEq s] (M : CMatrix s) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ‖M‖ ≤ δ) :
    Mᴴ * M ≤ (δ ^ 2 : ℝ) • (1 : CMatrix s) :=
  conjTranspose_mul_self_le_of_norm_le M hδ h

/-- The main theorem, restated verbatim. -/
example (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (m : ℕ) (c : Fin m → ℝ) (A : Fin m → CMatrix a) (B : Fin m → CMatrix b)
    (hinv : ∀ i, (A i).IsHermitian ∧ A i * A i = 1 ∧ (B i).IsHermitian ∧ B i * B i = 1)
    (K : CMatrix (a × b)) (hK : K = ∑ i, (c i : ℂ) • Matrix.kronecker (A i) (B i))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ gates : List (Gate a b),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ ∑ i, |c i| ∧
      (gateProduct gates - NormedSpace.exp (Complex.I • K))ᴴ *
          (gateProduct gates - NormedSpace.exp (Complex.I • K)) ≤
        (δ ^ 2 : ℝ) • (1 : CMatrix (a × b)) :=
  exists_gateProduct_approx_exp a b m c A B hinv K hK δ hδ

/-- The empty gate list: for `m = 0` the Hamiltonian is zero and the product is
the identity. -/
example (δ : ℝ) (hδ : 0 < δ) :
    ∃ gates : List (Gate (Fin 2) (Fin 2)),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ ∑ i : Fin 0, |Fin.elim0 i| ∧
      (gateProduct gates - NormedSpace.exp (Complex.I • (0 : CMatrix (Fin 2 × Fin 2))))ᴴ *
          (gateProduct gates - NormedSpace.exp (Complex.I • (0 : CMatrix (Fin 2 × Fin 2)))) ≤
        (δ ^ 2 : ℝ) • (1 : CMatrix (Fin 2 × Fin 2)) :=
  exists_gateProduct_approx_exp (Fin 2) (Fin 2) 0 Fin.elim0 Fin.elim0 Fin.elim0
    (fun i => i.elim0) 0 (by simp) δ hδ

/-- A concrete one-gate instance on two qubits: `K = ½ (Z ⊗ Z)` with
`Z = diag(1, −1)`, approximated to error `1/10`. -/
example :
    ∃ gates : List (Gate (Fin 2) (Fin 2)),
      (∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
        (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1) ∧
      gateAngleSum gates ≤ ∑ _i : Fin 1, |(1 / 2 : ℝ)| ∧
      (gateProduct gates - NormedSpace.exp (Complex.I •
          ((1 / 2 : ℂ) • Matrix.kronecker weakSignPhase weakSignPhase)))ᴴ *
        (gateProduct gates - NormedSpace.exp (Complex.I •
          ((1 / 2 : ℂ) • Matrix.kronecker weakSignPhase weakSignPhase))) ≤
        ((1 / 10) ^ 2 : ℝ) • (1 : CMatrix (Fin 2 × Fin 2)) := by
  have hZ : weakSignPhase.IsHermitian ∧ weakSignPhase * weakSignPhase = 1 := by
    refine ⟨?_, ?_⟩
    · rw [weakSignPhase, Matrix.isHermitian_diagonal_iff]
      intro i
      fin_cases i <;> simp [IsSelfAdjoint]
    · rw [weakSignPhase, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      ext i
      fin_cases i <;> simp
  exact exists_gateProduct_approx_exp (Fin 2) (Fin 2) 1 (fun _ => 1 / 2)
    (fun _ => weakSignPhase) (fun _ => weakSignPhase) (fun _ => ⟨hZ.1, hZ.2, hZ.1, hZ.2⟩)
    ((1 / 2 : ℂ) • Matrix.kronecker weakSignPhase weakSignPhase) (by simp) (1 / 10) (by norm_num)

end Decoupling.LOCC
