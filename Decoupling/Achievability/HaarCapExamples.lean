import Decoupling.Achievability.HaarCap

/-!
Regression checks for the normalized Haar measure on unit vectors: the public
interface, the three main theorems restated verbatim, and the concrete values
of the cap measure at `b = 0` and `b = 1`.
-/

open scoped BigOperators ENNReal

open Decoupling.Achievability MeasureTheory

#check UnitVec
#check unitVecMul
#check norm_toLp_mulVec_unitary'
#check haarVec
#check isProbabilityMeasure_haarVec
#check measurePreserving_haarVec_unitary
#check haarVec_cap

/-- The measure is a probability measure. -/
example {r : ℕ} (hr : 0 < r) : IsProbabilityMeasure (haarVec r) :=
  isProbabilityMeasure_haarVec hr

/-- It is invariant under every unitary. -/
example {r : ℕ} (U : Matrix.unitaryGroup (Fin r) ℂ) :
    MeasurePreserving (fun v : UnitVec r => unitVecMul U v) (haarVec r) (haarVec r) :=
  measurePreserving_haarVec_unitary U

/-- The cap measure formula, restated verbatim. -/
example {r : ℕ} (hr : 2 ≤ r) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (haarVec r {v : UnitVec r | 1 - ‖v.1.ofLp ⟨r - 1, by omega⟩‖ ^ 2 ≤ b}).toReal =
      b ^ (r - 1) :=
  haarVec_cap hr hb0 hb1

/-- A concrete case: on `ℂ³` the cap `1 − |v_3|² ≤ 1/4` has measure `1/16`. -/
example :
    (haarVec 3 {v : UnitVec 3 | 1 - ‖v.1.ofLp ⟨2, by omega⟩‖ ^ 2 ≤ (1 / 4 : ℝ)}).toReal =
      (1 / 4 : ℝ) ^ 2 := by
  simpa using haarVec_cap (r := 3) (by norm_num) (b := (1 / 4 : ℝ)) (by norm_num) (by norm_num)

/-- The endpoints: the cap `1 − |v_r|² ≤ 0` has measure `0`. -/
example {r : ℕ} (hr : 2 ≤ r) :
    (haarVec r {v : UnitVec r | 1 - ‖v.1.ofLp ⟨r - 1, by omega⟩‖ ^ 2 ≤ (0 : ℝ)}).toReal = 0 := by
  have h := haarVec_cap hr (b := (0 : ℝ)) le_rfl zero_le_one
  simpa [zero_pow (by omega : r - 1 ≠ 0)] using h
