import Decoupling.Probability.ShiftedBudgets

open Filter
open scoped Topology

namespace Decoupling.Probability

example {β : ℝ} {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 β) := by
  exact tendsto_succ_div_nat hb

example (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) / (n : ℝ) - (b n : ℝ) / (n : ℝ))
      atTop (𝓝 0) := by
  exact tendsto_succ_div_nat_sub_div_nat b

example {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_div_nat_of_sq_div_nat hb

example {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_succ_sq_div_nat_of_sq_div_nat hb

example {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (b n : ℝ)) atTop atTop := by
  exact tendsto_atTop_of_sq_div_nat_atTop hb

example {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  exact tendsto_succ_sq_div_nat_atTop hb

example {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (b n : ℝ) ^ 2) atTop (𝓝 1) := by
  exact tendsto_succ_sq_div_sq hb

example {b : ℕ → ℕ} {β c : ℝ} (hc : c ≠ 0)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 β)) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop (𝓝 (β / c)) := by
  exact tendsto_sq_div_mul_n hc hb

example {b : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop atTop := by
  exact tendsto_sq_div_mul_n_atTop hc hb

example {b : ℕ → ℕ} {β c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop (𝓝 β) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 (c * β)) := by
  exact tendsto_sq_div_mul_n_iff (b := b) (β := β) (c := c) hc

example {b : ℕ → ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (c * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  exact tendsto_sq_div_mul_n_atTop_iff (b := b) (c := c) hc

example (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) (β : ℝ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 β) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 (4 * v * β)) := by
  exact tendsto_sq_div_four_mul_n_iff v hv b β

example (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_sq_div_four_mul_n_nhds_zero_iff v hv b

example (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  exact tendsto_sq_div_four_mul_n_atTop_iff v hv b

example (v : ℝ) (hv : 0 < v) {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) := by
  exact tendsto_succ_sq_div_four_mul_n v hv hb

example (v : ℝ) (hv : 0 < v) {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop := by
  exact tendsto_succ_sq_div_four_mul_n_atTop v hv hb

example (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop (𝓝 0) ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
  exact tendsto_succ_sq_div_four_mul_n_nhds_zero_iff v hv b

example (v : ℝ) (hv : 0 < v) (b : ℕ → ℕ) :
    Tendsto (fun n : ℕ => ((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) atTop atTop ↔
      Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop := by
  exact tendsto_succ_sq_div_four_mul_n_atTop_iff v hv b

example (v : ℝ) (hv : 0 < v) {b : ℕ → ℕ}
    (hb : Tendsto (fun n : ℕ => (b n : ℝ) ^ 2 / (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ => (((b n + 1 : ℕ) : ℝ) ^ 2 / (4 * v * (n : ℝ))) /
        ((b n : ℝ) ^ 2 / (4 * v * (n : ℝ)))) atTop (𝓝 1) := by
  exact tendsto_succ_sq_div_four_mul_n_div_sq_div_four_mul_n v hv hb

end Decoupling.Probability
