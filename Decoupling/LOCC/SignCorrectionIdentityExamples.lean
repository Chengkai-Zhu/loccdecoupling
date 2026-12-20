import Decoupling.LOCC.SignCorrectionIdentity

/-!
Regression checks for the identity protocol and the arc bound: the public
interface, the five theorems restated verbatim, and the empty gate list as a
concrete instance of the arc bound.
-/

open scoped BigOperators ComplexOrder MatrixOrder Matrix Matrix.Norms.L2Operator

open QIT

namespace Decoupling.LOCC.SignCorrectionIdentity

#check C3
#check m0
#check gateProduct_re_ge_cos
#check traceNorm_conj_sub_le_four_sin_half
#check identity_corner
#check exists_hSim_of_two_le
#check exists_hSim_of_small_M

/-- The two constants have the values of the design. -/
example : C3 = 2500 := rfl

example : m0 = 1 / 32 := rfl

/-- The arc bound, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    (hT : gateAngleSum gates ≤ Real.pi) :
    (2 * Real.cos (gateAngleSum gates)) • (1 : CMatrix (Prod a b)) ≤
      gateProduct gates + (gateProduct gates)ᴴ :=
  gateProduct_re_ge_cos gates hinv hT

/-- The integrated arc bound, restated verbatim. -/
example {a b r : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype r]
    [DecidableEq r] (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    (hT : gateAngleSum gates ≤ Real.pi) (τ : State (Prod r (Prod a b))) :
    traceNorm (τ.matrix - (Matrix.kronecker (1 : CMatrix r) (gateProduct gates)) * τ.matrix *
      (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤
      4 * Real.sin (gateAngleSum gates / 2) :=
  traceNorm_conj_sub_le_four_sin_half gates hinv hT τ

/-- The corner inequality, restated verbatim. -/
example {δ T : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2) (hT0 : 0 ≤ T)
    (hM : T + Real.logb 2 (1 / δ) < m0) : 4 * Real.sin (T / 2) ≤ δ :=
  identity_corner hδ0 hδ hT0 hM

/-- The `δ ≥ 2` case of the literal `hSim` body, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    {δ : ℝ} (hδ : 2 ≤ δ) :
    ∃ (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
      budget ≤ ⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧ P.maxBellCost ≤ budget ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel budget P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ :=
  exists_hSim_of_two_le gates hinv hδ

/-- The `0 < δ < 2`, `M < m0` case of the literal `hSim` body, restated verbatim. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (gates : List (Gate a b))
    (hinv : ∀ g ∈ gates, (g.2.1).IsHermitian ∧ g.2.1 * g.2.1 = 1 ∧
      (g.2.2).IsHermitian ∧ g.2.2 * g.2.2 = 1)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < 2)
    (hM : gateAngleSum gates + Real.logb 2 (1 / δ) < m0) :
    ∃ (budget : ℕ) (P : MultiRoundLOCC (Prod a (BellHalf budget)) (Prod b (BellHalf budget)) a b),
      budget ≤ ⌈C3 * (gateAngleSum gates + Real.logb 2 (1 / δ))⌉₊ ∧ P.maxBellCost ≤ budget ∧
      ∀ (r : Type) [Fintype r] [DecidableEq r] (τ : State (Prod r (Prod a b))),
        traceNorm ((((Channel.idChannel r).prod (effectiveChannel budget P)).applyState τ).matrix -
          Matrix.kronecker (1 : CMatrix r) (gateProduct gates) * τ.matrix *
            (Matrix.kronecker (1 : CMatrix r) (gateProduct gates))ᴴ) ≤ δ :=
  exists_hSim_of_small_M gates hinv hδ0 hδ hM

/-- The empty gate list is a concrete instance of the arc bound. -/
example {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] :
    (2 * Real.cos (gateAngleSum ([] : List (Gate a b)))) • (1 : CMatrix (Prod a b)) ≤
      gateProduct ([] : List (Gate a b)) + (gateProduct ([] : List (Gate a b)))ᴴ :=
  gateProduct_re_ge_cos [] (by simp) (by simp [gateAngleSum]; exact Real.pi_pos.le)

end Decoupling.LOCC.SignCorrectionIdentity
