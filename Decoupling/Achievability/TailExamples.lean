import Decoupling.Achievability.Tail

/-! A negative least weight and the dimension-two Haar detection factor. -/

open MeasureTheory

namespace Decoupling.Achievability

example (w : ℤ → ℝ) (hw : ∀ k ∈ Finset.Icc (-1:ℤ) 2, 0 ≤ w k)
    (hnorm : ∑ k ∈ Finset.Icc (-1:ℤ) 2, w k = 1)
    (hmean : (∑ k ∈ Finset.Icc (-1:ℤ) 2, ((k:ℝ) - (-1)) * w k) ≤ 5/8) :
    1/2 ≤ ∑ k ∈ (Finset.Icc (-1:ℤ) 2).filter (fun k : ℤ => (k:ℝ) ≤ 1/4), w k := by
  apply tail_markov _ _ (m := -1) (by norm_num) hw hnorm _ (by linarith)
  intro k hk
  have h := (Finset.mem_Icc.mp hk).1
  exact fun hl => False.elim ((not_lt.mpr (show (-1:ℝ) ≤ k by exact_mod_cast h)) hl)

example {n s h : ℕ} (W : TailWitness (r := 2) (by decide) n s h) :
    1/16 ≤ ∫ v, W.detect (1/4) v ∂haarVec 2 := by
  convert W.average (a := 1/4) (by norm_num) (by norm_num) using 1
  norm_num

#print axioms tail_markov
#print axioms tail_weightcap
#print axioms TailWitness.cap
#print axioms TailWitness.integrable
#print axioms TailWitness.average
#print axioms tail_detect
#print axioms tail_trace_bound
#print axioms tail_bound

end Decoupling.Achievability
