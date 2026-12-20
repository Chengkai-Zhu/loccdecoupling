import Decoupling.Achievability.FiniteInputChannels

open Decoupling.Achievability Decoupling.LOCC QIT

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (ρ : State (a × b)) (h : ℕ) :
    (retainSites a b 0 h).applyState (ρ.tensorPowerBipartite (0+h)) =
      ρ.tensorPowerBipartite 0 :=
  retainSites_iid ρ 0 h

example (ρ : State (a × b)) (s : ℕ) :
    (retainSites a b s 0).applyState (ρ.tensorPowerBipartite s) =
      ρ.tensorPowerBipartite s :=
  retainSites_iid ρ s 0

#print axioms retainSites
#print axioms retainSites_free
#print axioms retainSites_iid
#print axioms attachPacket
#print axioms attachPacket_map
#print axioms finitePre
#print axioms finitePre_free
#print axioms retainSites_extension
