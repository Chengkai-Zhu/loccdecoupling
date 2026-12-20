import Decoupling.LOCC.RepairRankBlock

/-! Orthogonal block projections and their residual weights. -/

open QIT Decoupling.LOCC Decoupling.LOCC.RepairRankCut
open scoped Matrix ComplexOrder MatrixOrder

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ χ : State (a × b)) (P : CMatrix (a × b)) (hP : P.IsHermitian)
    (hid : P * P = P) (hs : P * σ.matrix = σ.matrix) (hc : P * χ.matrix = 0)
    (p : unitInterval) (hp : 0 < (p : ℝ)) :
    ∃ ξ : State (TensorPower a 1 × TensorPower b 1),
      (convexMix p p.2.1 p.2.2 σ χ).tensorPowerBipartite 1 =
        convexMix p p.2.1 p.2.2 (σ.tensorPowerBipartite 1) ξ := by
  obtain ⟨_,_,_,ξ,q,hq,_,hm⟩ := exists_block_mix σ χ P hP hid hs hc p hp 1 le_rfl
  have he : q = p := Subtype.ext (by simpa using hq)
  subst q
  exact ⟨ξ,hm⟩

#print axioms tensor_mul
#print axioms tensor_one
#print axioms tensor_hermitian
#print axioms tensor_state
#print axioms tensor_const_smul
#print axioms exists_block_mix
