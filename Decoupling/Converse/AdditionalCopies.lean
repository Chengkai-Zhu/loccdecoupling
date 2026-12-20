import Decoupling.Converse.Heisenberg
import Decoupling.Converse.InstrumentOps
import Decoupling.Converse.SubSeparable
import Decoupling.Converse.FixedTolerances
import Decoupling.Converse.LocalTest
import Decoupling.Converse.SeparatingScore
import Decoupling.Converse.LocalTestConstruction

/-!
# Lemma `sm:lem:gain` (additional copies)

This module exports the concrete form of Lemma `sm:lem:gain` (lines 989–997):
for every entangled bipartite state `ρ` there are constants `u_ρ, C_0 > 0` such
that for `1 ≤ k ≤ n`, every adaptive multi-round LOCC protocol `P` with
`budget` physical Bell pairs mapping `α_{n−k}` to within `1/4` of `α_n`
satisfies
`budget ≥ k u_ρ − C_0 √n`.

The proof instantiates the conditional gain theorem `gain_of_localTest` with
the concrete local test `localTestOfScore` built from the separating
measurement `exists_separatingMeasurement`.  Nothing from `Threshold.lean` is
imported here.
-/

open scoped BigOperators ComplexOrder MatrixOrder NNReal

open QIT Matrix Decoupling.LOCC

namespace Decoupling.Converse

noncomputable section

/-- **Lemma `sm:lem:gain` (Additional copies), lines 989–997.**
For each entangled `ρ` there are `u_ρ, C_0 > 0` such that for `1 ≤ k ≤ n` and
every adaptive tree `P` with `budget` physical Bell pairs, converting `α_{n−k}`
to within `1/4` of `α_n` costs at least `k u_ρ − C_0 √n` Bell pairs. -/
theorem additionalCopies {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : State (Prod a b)) (hent : ¬ Decoupling.Converse.IsSeparable ρ)
    (hGL : GLSmoothingEstimate (dimAB a b)) (hMM : MinimaxIdentification a b ρ) :
    ∃ u C0 : ℝ, 0 < u ∧ 0 < C0 ∧
      ∀ (n k budget : ℕ), 1 ≤ k → k ≤ n →
        ∀ P : MultiRoundLOCC (Prod (TensorPower a (n - k)) (BellHalf budget))
            (Prod (TensorPower b (n - k)) (BellHalf budget)) (TensorPower a n) (TensorPower b n),
          traceNorm (((P.realization.comp (appendBellResource budget)).applyState
              (ρ.tensorPowerBipartite (n - k))).matrix - (ρ.tensorPowerBipartite n).matrix) ≤ 1 / 4 →
          (budget : ℝ) ≥ (k : ℝ) * u - C0 * Real.sqrt (n : ℝ) := by
  let S : SeparatingMeasurement a b ρ := exists_separatingMeasurement ρ hent
  obtain ⟨u, C0, hu, hC0, hgain⟩ :=
    gain_of_localTest ρ S.score hGL hMM (fun k m => localTestOfScore S k m)
  refine ⟨u, C0, hu, hC0, fun n k budget hk hkn P herr => ?_⟩
  exact hgain (n - k) k n budget hk (Nat.sub_add_cancel hkn).symm P herr

end

end Decoupling.Converse
