import Decoupling.LOCC.ResourceComposition

open QIT Decoupling.LOCC

example {a b x : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype x] [DecidableEq x] (P : MultiRoundLOCC a b a b) (ω : State (a × b))
    (σ : State (x × x)) :
    (P.withIdle x x).realization.map (localPair ω.matrix σ.matrix) =
      localPair (P.realization.applyState ω).matrix σ.matrix :=
  P.withIdle_localPair _ _

example (k : ℕ) :
    let e := TensorPower.takeDropEquiv (Fin 2) k 0
    (Channel.reindex (Equiv.prodCongr e e)).map (bellResource (k+0)).matrix =
      localPair (bellResource k).matrix (bellResource 0).matrix := splitBellResource k 0

#print axioms Decoupling.LOCC.MultiRoundLOCC.withIdle_localPair
#print axioms Decoupling.LOCC.MultiRoundLOCC.onResource_cost
#print axioms Decoupling.LOCC.MultiRoundLOCC.onResource_localPair
#print axioms Decoupling.LOCC.splitBellResource
#print axioms Decoupling.LOCC.exists_with_reserve
#print axioms Decoupling.LOCC.run_prepared_resource
#print axioms Decoupling.LOCC.run_resource_error_le
