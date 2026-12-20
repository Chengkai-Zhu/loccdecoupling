import Decoupling.Achievability.Assembly

open QIT Decoupling.LOCC
namespace Decoupling.Achievability

example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (a × b))
    (h : ∀ n h : ℕ, 1 ≤ h → h < n → n < h^2 → ∃ t ≤ 3*h,
      FiniteControlEstimate (ρ.tensorPowerBipartite n) t (5*h)
        (7 * Real.exp (-1 * (h : ℝ)^2 / n))) : eqFree ρ :=
  eqFree_of_finiteControl ρ 5 3 (C := 7) (c := 1) (by norm_num) (by norm_num) h

#print axioms id_prod_comp_map
#print axioms simulated_error_le
#print axioms finiteControl_protocol
#print axioms linear_exact_protocol
#print axioms eqFree_of_finiteControl

end Decoupling.Achievability
