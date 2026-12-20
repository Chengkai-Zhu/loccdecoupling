import Decoupling.LOCC.ResourceMonotonicity

open scoped BigOperators ComplexOrder MatrixOrder

open QIT

namespace Decoupling.LOCC

noncomputable section

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (τ : State (Prod a b)) :
    (effectiveChannel (budget + 1) (enlargeProtocolSucc budget P)).applyState τ =
      (effectiveChannel budget P).applyState τ :=
  enlargeProtocolSucc_effectiveChannel_applyState budget P τ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ)
    (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b)
    (ρ : State (Prod a b)) :
    protocolError (budget + 1) (enlargeProtocolSucc budget P) ρ = protocolError budget P ρ :=
  enlargeProtocolSucc_protocolError budget P ρ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (budget : ℕ) (ρ : State (Prod a b)) :
    operationalError (budget + 1) ρ ≤ operationalError budget ρ :=
  operationalError_succ_le budget ρ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m n : ℕ} (h : m ≤ n) (ρ : State (Prod a b)) :
    operationalError n ρ ≤ operationalError m ρ :=
  operationalError_antitone h ρ

example {a b : Type} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {m n : ℕ} (h : m ≤ n) (copies : ℕ)
    (ρ : State (Prod a b)) :
    iidOperationalError copies n ρ ≤ iidOperationalError copies m ρ :=
  iidOperationalError_antitone h copies ρ

end

end Decoupling.LOCC
