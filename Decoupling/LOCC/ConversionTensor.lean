import Decoupling.LOCC.ConversionSteps

open QIT Matrix

namespace Decoupling.LOCC
noncomputable section

variable {a b c d x y : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype x] [DecidableEq x]
  [Fintype y] [DecidableEq y] {k t : ℕ}

theorem bipartiteProd_exch (ρ : State (a × b)) (σ : State (c × d)) :
    (bipartiteProd ρ σ).reindex ((Equiv.prodComm a c).prodCongr (Equiv.prodComm b d)) =
      bipartiteProd σ ρ := by
  apply State.ext
  ext i j
  exact mul_comm (ρ.matrix (i.1.2,i.2.2) (j.1.2,j.2.2))
    (σ.matrix (i.1.1,i.2.1) (j.1.1,j.2.1))

theorem bipartiteProd_join (ρ : State (a × b)) (n m : ℕ) :
    (bipartiteProd (ρ.tensorPowerBipartite n) (ρ.tensorPowerBipartite m)).reindex
      ((TensorPower.takeDropEquiv a n m).symm.prodCongr
        (TensorPower.takeDropEquiv b n m).symm) = ρ.tensorPowerBipartite (n+m) := by
  exact tensorPowerBipartite_prod_reindex_pairAppend ρ n m

namespace ConversionStep

variable {ρ : State (a × b)} {σ : State (c × d)} {τ : State (x × y)} {ε δ : ℝ}

theorem idleLeft (h : ConversionStep k ε ρ σ) (τ : State (x × y)) :
    ConversionStep k ε (bipartiteProd τ ρ) (bipartiteProd τ σ) :=
  before _ _ (bipartiteProd_exch τ ρ) ((h.idle τ).after _ _ (bipartiteProd_exch σ τ))

theorem tensor {r s : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    {ν : State (r × s)} (h : ConversionStep k ε ρ σ) (g : ConversionStep t δ τ ν) :
    ConversionStep (k+t) (ε+δ) (bipartiteProd ρ τ) (bipartiteProd σ ν) :=
  (h.idle τ).trans (g.idleLeft σ)

theorem copies (h : ConversionStep 0 0 ρ σ) (N : ℕ) :
    ConversionStep 0 0 (ρ.tensorPowerBipartite N) (σ.tensorPowerBipartite N) := by
  induction N with
  | zero =>
    exact layout (Equiv.refl PUnit) (Equiv.refl PUnit) (by apply State.ext; rfl)
  | succ N ih =>
    have H := h.tensor ih
    rw [add_zero, add_zero] at H
    exact H

end ConversionStep
end
end Decoupling.LOCC
