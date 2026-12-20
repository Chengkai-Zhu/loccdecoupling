import Decoupling.Representation.SpechtCyclic
import Decoupling.Representation.SpechtVector
import Decoupling.Representation.YoungDominance

/-!
# Specht modules in the row-tabloid model

A tabloid records the row of each number, so its basis element is a delta
function on words of fixed profile. Alternating the columns of the chosen
tableau gives a polytabloid. Its permutation orbit spans the Specht module.
-/

open QIT

namespace Decoupling.Representation
noncomputable section
variable {r n : ℕ} (p : DominantWeight r n)

/-- The column-alternating sum of the tabloids of a numbered Young diagram. -/
def youngPolytabloid : WordSpace r n := spechtVector (youngCol p) (youngRow p)

theorem youngPolytabloid_apply : youngPolytabloid p (youngRow p) = 1 :=
  spechtVector_apply_self _ _ (youngCell_injective p)

theorem youngPolytabloid_ne_zero : youngPolytabloid p ≠ 0 := by
  intro he
  have h := youngPolytabloid_apply p
  rw [he, Pi.zero_apply] at h
  exact zero_ne_one h

theorem youngPolytabloid_alternating : ColumnAlternating (youngCol p) (youngPolytabloid p) :=
  spechtVector_columnAlternating _ _

theorem youngPolytabloid_profile :
    youngPolytabloid p ∈ wordProfileSubmodule r n (fun i ↦ (p.val i).val) := by
  rw [← youngRow_profile p]
  exact spechtVector_mem_wordProfileSubmodule _ _

/-- In this tabloid module the column-sign space is one-dimensional. -/
theorem alternating_eq_smul_polytabloid {v : WordSpace r n}
    (ha : ColumnAlternating (youngCol p) v)
    (hm : v ∈ wordProfileSubmodule r n (fun i ↦ (p.val i).val)) :
    v = v (youngRow p) • youngPolytabloid p := by
  let w := v - v (youngRow p) • youngPolytabloid p
  have hw : ColumnAlternating (youngCol p) w :=
    ha.sub ((youngPolytabloid_alternating p).smul _)
  have hp : w ∈ wordProfileSubmodule r n (fun i ↦ (p.val i).val) :=
    Submodule.sub_mem _ hm (Submodule.smul_mem _ _ (youngPolytabloid_profile p))
  have hz : w (youngRow p) = 0 := by simp [w, youngPolytabloid_apply]
  apply sub_eq_zero.mp
  funext y
  change w y = 0
  by_contra h
  have hd : ColumnDistinct p y := hw.injective h
  obtain ⟨σ,hσ,he⟩ := hd.exists_perm (Classical.byContradiction fun hn ↦ h (hp y hn))
  exact h (he ▸ hw.zero_permuteWord hz σ hσ)

/-- The Specht module as a subrepresentation of the space of words. -/
def spechtModule : Subrepresentation (permRepresentation (Fin r) n) :=
  cyclicSubrep (permRepresentation (Fin r) n) (youngPolytabloid p)

abbrev spechtRepresentation := (spechtModule p).toRepresentation

def spechtGenerator : (spechtModule p).toSubmodule :=
  cyclicGenerator (permRepresentation (Fin r) n) (youngPolytabloid p)

theorem spechtModule_le_profile :
    (spechtModule p).toSubmodule ≤ wordProfileSubmodule r n (fun i ↦ (p.val i).val) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨σ,rfl⟩
  intro y hy
  change youngPolytabloid p (permuteWord n σ⁻¹ y) = 0
  exact youngPolytabloid_profile p _ (by rwa [wordProfile_permuteWord])

end
end Decoupling.Representation
