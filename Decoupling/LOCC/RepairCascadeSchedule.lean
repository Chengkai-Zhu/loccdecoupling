import Decoupling.LOCC.RepairOracleTileCost

/-!
# Parameters for iterated single-error repair

At level i, each new block consists of B i previous blocks. Searching
each column costs f (B i). The sequence q bounds the probability of a
bad block, and the selected level depends only on the output length.
-/

open Filter
open scoped Topology

namespace Decoupling.LOCC

/-- A scalar schedule, including the two limits used by the tiling protocol. -/
structure RepairCascadeSchedule (f : ℕ → ℕ) (g : ℝ) where
  B : ℕ → ℕ
  m : ℕ → ℕ
  c : ℕ → ℕ
  q : ℕ → ℝ
  stage : ℕ → ℕ
  B_ge : ∀ i, 2 ≤ B i
  m_zero : m 0 = 1
  m_succ : ∀ i, m (i+1) = B i * m i
  m_pos : ∀ i, 0 < m i
  c_zero : c 0 = 0
  c_succ : ∀ i, c (i+1) = B i * c i + m i * f (B i)
  cost_le : ∀ i, (c i : ℝ) ≤ g * m i
  q_pos : ∀ i, 0 < q i
  q_succ : ∀ i, (B i:ℝ)^2 * q i^2 ≤ q (i+1)
  size_grows : Tendsto m atTop atTop
  error_decay : Tendsto (fun i => q i * (m (i+1):ℝ)^2) atTop (𝓝 0)
  stage_bounds : ∀ N, 0 < N → m (stage N)^2 ≤ N ∧ N < m (stage N + 1)^2
  size_vanish : Tendsto (fun N : ℕ => (m (stage N):ℝ) / N) atTop (𝓝 0)
  error_vanish : Tendsto (fun N : ℕ => (N:ℝ) * q (stage N)) atTop (𝓝 0)

end Decoupling.LOCC
