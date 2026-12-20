import Decoupling.Representation.ShuffleDecoder

open scoped MatrixOrder ComplexOrder
open QIT QIT.TensorPower Matrix Decoupling.LOCC Decoupling.Achievability

namespace Decoupling.Representation

variable {a b : Type} {r s h : ℕ} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable {D : Mat r} {C : PolarControl r} {p : ℝ}

theorem exists_finiteDecoder_post_contract (F : FiniteControl r (s+h) s D C p) (hh : 1 ≤ h)
    (E : Matrix (a × b) (Fin r) ℂ) (he : Eᴴ * E = 1)
    (α : State (TensorPower a (s+h))) (β : State (TensorPower b (s+h))) :
    ∃ (τ : State (TensorPower a (s+h) × TensorPower b (s+h)))
      (post : Channel ((Fin F.M × (Fin s → a)) × (Fin s → b))
        (TensorPower a (s+h) × TensorPower b (s+h))),
      BellRealizable (h * ceilLog2 (Fintype.card b)) post ∧
      ∀ {R : Type} [Fintype R] [DecidableEq R] (Y : CMatrix ((Fin F.M × Word r s) × R)),
        ((Channel.idChannel R).prod post).map (present (controlEmbedding E s F.M) Y) =
          (Channel.reindex (Equiv.prodComm _ R)).map
            (((finiteDecoder F (physicalSupport (s+h) E) (physicalSupport_isometry _ E he) τ).prod
              (Channel.idChannel R)).map Y) :=
  exists_finiteDecoder_post F hh E he α β

end Decoupling.Representation
