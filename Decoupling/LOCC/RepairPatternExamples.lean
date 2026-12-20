import Decoupling.LOCC.RepairPattern

open QIT Matrix
namespace Decoupling.LOCC
variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ σ : State (a × b)) (P : CMatrix (a × b)) (hp : P.IsHermitian)
    (hρ : P * ρ.matrix = ρ.matrix) (hσ : P * σ.matrix = 0)
    (p : unitInterval) {n : ℕ} (x : Fin n → Fin 2) :
    (repairPattern P x * ((convexMix p p.2.1 p.2.2 ρ σ).tensorPowerBipartite n).matrix *
      star (repairPattern P x)).trace = (flaggedWeight p x : ℂ) := by
  rw [repairPattern_branch ρ σ P hp hρ hσ, Matrix.trace_smul,
    State.trace_eq_one, smul_eq_mul, mul_one]

example (ρ σ : State (a × b)) (P : CMatrix (a × b))
    (hρ : P * ρ.matrix = ρ.matrix) (hσ : P * σ.matrix = 0)
    {n : ℕ} (x y : Fin n → Fin 2) (hne : y ≠ x) :
    repairPattern P x * (reliabilityString ρ σ n y).matrix = 0 := by
  rw [repairPattern_string ρ σ P hρ hσ, ite_eq_right hne]

#print axioms pattern_tensor_mul
#print axioms pattern_tensor_one
#print axioms repairPattern_star
#print axioms repairPattern_idempotent
#print axioms repairPattern_complete
#print axioms repairPattern_string
#print axioms repairPattern_branch

end Decoupling.LOCC
