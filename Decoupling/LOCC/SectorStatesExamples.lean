import Decoupling.LOCC.SectorStates

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

variable {n : ℕ}

/-- One-slot states on qutrit levels. -/
example : bellPairQ.trace = 1 := bellPairQ_trace

example : pair22Q.trace = 1 := pair22Q_trace

example : bellMinusPairQ.trace = 1 := bellMinusPairQ_trace

example : diagPairQ = (1 / 2 : ℂ) • bellPairQ + (1 / 2 : ℂ) • bellMinusPairQ :=
  diagPairQ_eq

/-- The target sector state is a normalized positive operator. -/
example (y : Fin n → Fin 2) : (sectorTarget y).PosSemidef := sectorTarget_posSemidef y

example (y : Fin n → Fin 2) : (sectorTarget y).trace = 1 := sectorTarget_trace y

/-- The output sector state is a normalized positive operator. -/
example (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (sectorOutput y S).PosSemidef := sectorOutput_posSemidef y S

example (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (sectorOutput y S).trace = 1 := sectorOutput_trace y S

/-- Averaging the output sector state over uniformly random product bits gives
the diagonal product state. -/
example (y : Fin n → Fin 2) (S : Finset (Fin n)) :
    (∑ z : Fin n → Fin 2,
      ((2 : ℝ)⁻¹ ^ n : ℂ) • slotProd (fun i =>
        if y i = 0 then pair22Q
        else if i ∈ S then bellPairQ
        else rankOneMatrix (fun s : Fin 3 => if s = bitQ (z i) then 1 else 0))) =
      sectorOutput y S :=
  sum_slotProd_randomBits y S

/-- The output sector state exceeds the gain times the target sector state by a
positive operator whose trace is one minus the gain. -/
example (j b : ℕ) (y : Fin n → Fin 2) (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ.filter (fun i => y i = 1))
    (hcard : S.card = min (j + b) (bellFlagCount y)) :
    (sectorOutput y S -
        Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y).PosSemidef ∧
      (sectorOutput y S -
        Decoupling.Flagged.gain j b (bellFlagCount y) • sectorTarget y).trace.re =
        1 - Decoupling.Flagged.gain j b (bellFlagCount y) :=
  sectorOutput_sub_gain_sectorTarget j b y S hS hcard

/-- Sector error bound: a mixture of output sector states with the conditional
law `q` is within `2 (1 - ∑ k, gain j b k * q k)` of the flagged target. -/
example (p : unitInterval) (j b : ℕ) (q : Fin (n + 1) → ℝ)
    (hq : q ∈ Decoupling.Flagged.ProbabilitySimplex n)
    (hcap : ∀ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k ≤
      Decoupling.Flagged.binomialWeight n (p : ℝ) k)
    (S : (Fin n → Fin 2) → Finset (Fin n))
    (hS : ∀ y, S y ⊆ Finset.univ.filter (fun i => y i = 1))
    (hcard : ∀ y, (S y).card = min (j + b) (bellFlagCount y)) :
    traceNorm
      ((∑ y : Fin n → Fin 2,
        (q (bellFlagCountFin y) / (n.choose (bellFlagCount y) : ℝ)) • sectorOutput y (S y)) -
        ∑ y : Fin n → Fin 2, flaggedWeight p y • sectorTarget y) ≤
      2 * (1 - ∑ k : Fin (n + 1), Decoupling.Flagged.gain j b k * q k) :=
  traceNorm_sum_sectorOutput_sub_target_le p j b q hq hcap S hS hcard

end

end Decoupling.LOCC
