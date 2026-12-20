import Decoupling.LOCC.RepairCascadeScheduleMass

open QIT Decoupling.LOCC

/-- Repeating the same embedding is an extreme case of overlapping tests. -/
example {f : ℕ → ℕ} {g : ℝ} {a b : Type}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (S : RepairCascadeSchedule f g) (i n : ℕ) (e : Fin (S.m i) ↪ Fin n)
    (P : CMatrix (a × b)) (hP : P.IsHermitian) (hi : P * P = P) (ω : State (a × b))
    (hω : ((1-P) * ω.matrix).trace.re ≤ S.q 0) :
    1 - 2 * S.q i ≤ (repairGoodProjection P (cascadeGoodSet S i (fun _ : Fin 2 => e)) *
      (ω.tensorPowerBipartite n).matrix).trace.re := by
  simpa using cascadeGoodSet_mass S i (fun _ : Fin 2 => e) P hP hi ω hω

#print axioms Decoupling.LOCC.cascadeGoodSet_mass
