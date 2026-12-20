import Decoupling.Converse.LocalizationSite

/-! Regression checks for the site ordering and the dimension factor. -/

open scoped MatrixOrder ComplexOrder Matrix
open QIT Matrix

namespace Decoupling.Converse.LocalizationSite

example {r s a b c d : Type} [DecidableEq s] [DecidableEq c] [DecidableEq d]
    (P : CMatrix (r × (a × b))) (u u' : r) (v v' : s) (i i' : a) (j j' : b)
    (k k' : c) (l l' : d) :
    siteProjection s c d P ((u,v), (i,k), (j,l)) ((u',v'), (i',k'), (j',l')) =
      P (u,i,j) (u',i',j') * (1 : CMatrix (s × (c × d))) (v,k,l) (v',k',l') := rfl

/-- The 2-by-3 pair gives factor 36 regardless of the size of either idle system. -/
example {r s c d : Type} [Fintype r] [DecidableEq r] [Fintype s] [DecidableEq s]
    [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    (P : CMatrix (r × (Fin 2 × Fin 3))) (hP : 0 ≤ P) (hle : P ≤ 1) (hid : P * P = P) :
    let Y := (Fin 2 × c) × (Fin 3 × d)
    let Φ := Channel.traceOutLeft (r × s) Y
    let p := siteProjection s c d P
    ∃ Ψ : Channel Y Y, (∀ σ, IsSeparable σ → IsSeparable (Ψ.applyState σ)) ∧
      ∀ Z, 0 ≤ Z → Φ.map (p * Z * pᴴ) ≤ (36 : ℝ) • Ψ.map (Φ.map Z) := by
  refine ⟨«replace» (Fin 2) (Fin 3) c d, fun _ h => replace_separable h, fun Z hZ => ?_⟩
  have hd : (dimAB (Fin 2) (Fin 3) : ℝ)^2 = 36 := by norm_num [dimAB]
  rw [← hd]
  exact site_bound s c d P hP hle hid Z hZ

#print axioms marginal_bound
#print axioms replace_map
#print axioms replace_separable
#print axioms replace_bound_of_discard_le
#print axioms idle_bound
#print axioms site_bound_contraction
#print axioms site_bound

end Decoupling.Converse.LocalizationSite
