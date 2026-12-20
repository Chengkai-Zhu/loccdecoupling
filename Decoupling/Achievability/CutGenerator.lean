import Decoupling.Achievability.ControlExpansion
import Decoupling.Achievability.ControlLog
import Decoupling.Achievability.FiniteCut
import Decoupling.Achievability.Assembly

/-!
# Turning the finite cutoff into a linear simulation budget

The support logarithms are chosen after the cutoff. The cost coefficient
depends only on the dimensions of the physical pair. In particular it is
independent of the quadrature, block length and smallest eigenvalue.
-/

open QIT Matrix Decoupling.LOCC
open scoped Real Matrix.Norms.L2Operator

namespace Decoupling.Achievability
noncomputable section

variable {a b m : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype m] [DecidableEq m] {s h n M r : ℕ}

/-- Simultaneous choice of all scalar phases and logarithms. -/
theorem cut_generators (x : Fin M → Matrix.unitaryGroup (Fin r) ℂ)
    (hn : 1 ≤ n) (hh : h ≤ n) :
    ∃ (z : Fin M → ℂ) (B : Fin M → Mat r), (∀ l, ‖z l‖ = 1) ∧
      (∀ l, (B l).IsHermitian) ∧ (∀ l, ‖B l‖ ≤ π / 2 * (h / (n : ℝ))) ∧
      (∀ l, (cutControl n h x l : Mat r) = z l • NormedSpace.exp (Complex.I • B l)) := by
  have h1 : (h : ℝ) / n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hh)
  choose z B hz hb hnorm he using fun l ↦ exists_small_generator (cutControl n h x l)
    ((cutControl_distance n h x l).trans_lt (h1.trans_lt (by norm_num)))
  exact ⟨z,B,hz,hb,fun l ↦ (hnorm l).trans
    (mul_le_mul_of_nonneg_left (cutControl_distance n h x l) (by positivity)),he⟩

/-- A dimension-only constant for simulation in laboratory coordinates. -/
def controlCost (a b : Type) [Fintype a] [Fintype b] : ℝ :=
  8 * (Fintype.card a : ℝ)^2 * (Fintype.card b : ℝ)^2 * (π/2)

/-- Supply the exact unitary expansion required by the simulation, after
lifting each generator to the physical pair. -/
theorem finiteControlEstimate_of_generator {A B : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : State (A × B)) (hs : s ≤ n) (hn : 1 ≤ n)
    (H : m → CMatrix (a × b)) (hh : ∀ l, (H l).IsHermitian)
    (hb : ∀ l, ‖H l‖ ≤ π/2 * ((h : ℝ) / n))
    (pre : Channel (A × B) ((m × (Fin s → a)) × (Fin s → b)))
    (post : Channel ((m × (Fin s → a)) × (Fin s → b)) (A × B))
    {t : ℕ} (hp : BellRealizable 0 pre) (hd : BellRealizable t post)
    {δ : ℝ} (he : let τ := ρ.canonicalPurification.state
      traceNorm (((Channel.idChannel (A × B)).prod post).map
        (controlledOutput pre (controlHamiltonian s H) τ) - (τ.marginalA.prod ρ).matrix) ≤ δ) :
    FiniteControlEstimate ρ t (controlCost a b * h) δ := by
  obtain ⟨D,U,V,w,hu,hv,hg,hw⟩ := control_unitary_expansion s H (by positivity) hb
  refine ⟨_,_,inferInstance,inferInstance,inferInstance,inferInstance,pre,post,D,U,V,w,_,
    hp,hd,hu,hv,hg,controlHamiltonian_hermitian s H hh,hw.trans ?_,he⟩
  have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
  calc
    _ ≤ 8 * (Fintype.card a : ℝ)^2 * (Fintype.card b : ℝ)^2 * n * (π/2 * (h / (n : ℝ))) := by
      gcongr
    _ = _ := by unfold controlCost; field_simp

end
end Decoupling.Achievability
