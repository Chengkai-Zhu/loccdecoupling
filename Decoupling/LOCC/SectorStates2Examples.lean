import Decoupling.LOCC.SectorStates2

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n : ℕ}

/-- The weight `2^(-n)` of each random bit string. -/
example (n : ℕ) : zWeight n = (2 : ℝ) ^ (-(n : ℤ)) := rfl

/-- The diagonal isometry `V|u⟩ = |u u⟩` from one register to the pair. -/
example (n : ℕ) (q : (Fin n → Fin 3) × (Fin n → Fin 3)) (u : Fin n → Fin 3) :
    diagIso n q u = if q.1 = u ∧ q.2 = u then (1 : ℂ) else 0 := rfl

/-- Lift of a one-register operator to the pair of registers: `V O V†`. -/
example (n : ℕ) (O : CMatrix (Fin n → Fin 3)) :
    lift2 n O = diagIso n * O * (diagIso n).conjTranspose := rfl

/-- Amplitude of the pure state produced for outcome `(y, z)`. -/
example (y z : Fin n → Fin 2) (S : Finset (Fin n))
    (s : (Fin n → Fin 3) × (Fin n → Fin 3)) :
    sectorPureAmp y z S s =
      ∏ i, if y i = 0 then flagAmp 0 (s.1 i) (s.2 i)
        else if i ∈ S then flagAmp 1 (s.1 i) (s.2 i)
        else (if s.1 i = bitQ (z i) then 1 else 0) * (if s.2 i = bitQ (z i) then 1 else 0) := rfl

/-- Target state of the flag sector `y` on both registers. -/
example (n : ℕ) (y : Fin n → Fin 2) : sectorTarget2 n y = lift2 n (sectorTarget y) := rfl

/-- Output state of the flag sector `y` on both registers. -/
example (n : ℕ) (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    sectorOutput2 n y S = lift2 n (sectorOutput y S) := rfl

/-- Function-label coordinates of the `n` qutrit pairs. -/
example (n : ℕ) (s : QutritString n × QutritString n) :
    labelEquiv n s = (tensorPowerEquiv n s.1, tensorPowerEquiv n s.2) := rfl

/-- T4a -/
example (n : ℕ) : (diagIso n).conjTranspose * diagIso n = 1 :=
  diagIso_conjTranspose_mul n

/-- T4b -/
example (n : ℕ) (O : CMatrix (Fin n → Fin 3)) (s t s' t' : Fin n → Fin 3) :
    lift2 n O (s, t) (s', t') = if s = t ∧ s' = t' then O s s' else 0 :=
  lift2_apply O s t s' t'

/-- T4c -/
example {n : ℕ} {O : CMatrix (Fin n → Fin 3)} (hO : O.PosSemidef) :
    (lift2 n O).PosSemidef :=
  lift2_posSemidef hO

/-- T4d -/
example {n : ℕ} (O : CMatrix (Fin n → Fin 3)) : (lift2 n O).trace = O.trace :=
  lift2_trace O

/-- T4e: linearity of the lift. -/
example {n : ℕ} {ι : Type} [Fintype ι] (f : ι → CMatrix (Fin n → Fin 3)) :
    lift2 n (∑ i, f i) = ∑ i, lift2 n (f i) :=
  lift2_sum f

example {n : ℕ} (r : ℂ) (O : CMatrix (Fin n → Fin 3)) :
    lift2 n (r • O) = r • lift2 n O :=
  lift2_smul r O

/-- T4f: the output is the average over the random bit strings of the pure states. -/
example {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (∑ z : Fin n → Fin 2, ((zWeight n : ℝ) : ℂ) • rankOneMatrix (sectorPureAmp y z S)) =
      sectorOutput2 n y S :=
  sectorOutput2_eq_sum y S

/-- T4g -/
example (n : ℕ) (y : Fin n → Fin 2) :
    (sectorTarget2 n y).PosSemidef :=
  sectorTarget2_posSemidef n y

/-- T4h -/
example (n : ℕ) (y : Fin n → Fin 2) : (sectorTarget2 n y).trace = 1 :=
  sectorTarget2_trace n y

/-- T4i -/
example (j b : ℕ) {n : ℕ} (y : Fin n → Fin 2) (S : Finset (Fin n))
    (hS : ∀ i ∈ S, y i = 1) (hcard : S.card = min (j + b) (bellFlagCount y)) :
    (sectorOutput2 n y S - ((Decoupling.Flagged.gain j b (bellFlagCount y) : ℝ) : ℂ) •
        sectorTarget2 n y).PosSemidef ∧
      (sectorOutput2 n y S - ((Decoupling.Flagged.gain j b (bellFlagCount y) : ℝ) : ℂ) •
        sectorTarget2 n y).trace.re = 1 - Decoupling.Flagged.gain j b (bellFlagCount y) :=
  sectorOutput2_sub_gain j b y S hS hcard

/-- T4m: mixture bound on both registers. -/
example (p : unitInterval) (n j b : ℕ)
    (q : Fin (n + 1) → ℝ) (hq : q ∈ Decoupling.Flagged.ProbabilitySimplex n)
    (hcap : ∀ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k ≤
      Decoupling.Flagged.binomialWeight n (p : ℝ) k)
    (S : (Fin n → Fin 2) → Finset (Fin n))
    (hS : ∀ y : Fin n → Fin 2, ∀ i ∈ S y, y i = 1)
    (hcard : ∀ y : Fin n → Fin 2, (S y).card = min (j + b) (bellFlagCount y)) :
    traceNorm
      ((∑ y : Fin n → Fin 2,
        ((q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ) : ℝ) : ℂ) •
          sectorOutput2 n y (S y)) -
        ∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y) ≤
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k) :=
  traceNorm_sum_sectorOutput2_sub_target2_le p n j b q hq hcap S hS hcard

/-- T4n: the flagged target in function-label coordinates. -/
example (p : unitInterval) (n : ℕ) :
    ((flaggedQutritState p).tensorPowerBipartite n).matrix =
      (∑ y : Fin n → Fin 2, ((flaggedWeight p y : ℝ) : ℂ) • sectorTarget2 n y).submatrix
        (labelEquiv n) (labelEquiv n) :=
  flaggedTarget_submatrix p n

/-- T4o -/
example (n : ℕ) (A : CMatrix ((Fin n → Fin 3) × (Fin n → Fin 3))) :
    traceNorm (A.submatrix (labelEquiv n) (labelEquiv n)) = traceNorm A :=
  traceNorm_submatrix_labelEquiv n A

/-- T4p: `|c_x|^2 = 2^-(|x| + b)` for the normalisation of the flagged input. -/
example {n : ℕ} (x : Fin n → Fin 2) (b : ℕ) :
    (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) *
      star (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf b) : ℝ) : ℝ) : ℂ)⁻¹) =
      (2 : ℂ) ^ (-((bellFlagCount x + b : ℕ) : ℤ)) :=
  flaggedBellAmp_norm_sq x b

/-- Regression: the random bit string weights at `n = 0, 1, 3`. -/
example : zWeight 0 = 1 ∧ zWeight 1 = 1 / 2 ∧ zWeight 3 = 1 / 8 := by
  norm_num [zWeight]

/-- Regression: the random bit strings of length two form a probability
distribution. -/
example : (∑ _z : Fin 2 → Fin 2, zWeight 2) = 1 := by
  simp [zWeight]
  norm_num

/-- Regression: the diagonal isometry on one position maps `|u⟩` to `|u u⟩` and
kills `|u v⟩` with `u ≠ v`. -/
example :
    diagIso 1 (fun _ => (0 : Fin 3), fun _ => 0) (fun _ => 0) = 1 ∧
      diagIso 1 (fun _ => (0 : Fin 3), fun _ => 1) (fun _ => 0) = 0 := by
  simp [diagIso, funext_iff]

/-- Regression: the lift of a one-position operator is supported on equal
strings. -/
example (O : CMatrix (Fin 1 → Fin 3)) :
    lift2 1 O (fun _ => (0 : Fin 3), fun _ => 0) (fun _ => 0, fun _ => 0) =
      O (fun _ => 0) (fun _ => 0) ∧
      lift2 1 O (fun _ => (0 : Fin 3), fun _ => 1) (fun _ => 0, fun _ => 0) = 0 := by
  rw [lift2_apply, lift2_apply]
  simp [funext_iff]

/-- Regression: with no positions and no Bell pairs, the squared normalisation
of the flagged input is one. -/
example (x : Fin 0 → Fin 2) :
    (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf 0) : ℝ) : ℝ) : ℂ)⁻¹) *
      star (((flagCoefficient x : ℝ) : ℂ) *
        ((Real.sqrt (Fintype.card (BellHalf 0) : ℝ) : ℝ) : ℂ)⁻¹) = 1 := by
  rw [flaggedBellAmp_norm_sq x 0]
  simp [bellFlagCount]

end

end Decoupling.LOCC
