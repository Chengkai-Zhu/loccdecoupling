import Decoupling.Achievability.FiniteEmbedding

open QIT Matrix Decoupling.Achievability
open scoped Matrix.Norms.L2Operator

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  {r M : ℕ}

-- Compression to the support recovers the original controlled gate.
example (E : Matrix (a × b) (Fin r) ℂ) (hE : Eᴴ * E = 1) (s : ℕ)
    (B : Fin M → Mat r) (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (z : Fin M → ℂ) (hx : ∀ l, (x l : Mat r) = z l • NormedSpace.exp (Complex.I • B l)) :
    (controlEmbedding E s M)ᴴ * (Matrix.kronecker (controlPhase a s z) (1 : CMatrix (Fin s → b)) *
      NormedSpace.exp (Complex.I • controlHamiltonian s (fun l ↦ E * B l * Eᴴ)) *
      controlEmbedding E s M) = finiteGate s x := by
  rw [phase_exp_control_embedding E hE s B x z hx, ← Matrix.mul_assoc,
    controlEmbedding_isometry E hE, Matrix.one_mul]

#print axioms embedding_norm_le
#print axioms embedding_hermitian
#print axioms embedding_exp
#print axioms controlEmbedding
#print axioms controlEmbedding_apply
#print axioms controlEmbedding_isometry
#print axioms controlPhase
#print axioms controlPhase_unitary
#print axioms phase_exp_control_embedding
#print axioms exp_control_embedding
