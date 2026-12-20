import Decoupling.LOCC.SupportRepair

open QIT Decoupling.LOCC

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

example (σ : State (a × b)) (hn : repairSupport σ ≠ 1)
    (h : ¬SchmittSutterNear σ) :
    ∃ χ : State (a × b), σ.matrix * χ.matrix = 0 ∧ ¬MixedRayRepair σ χ := by
  obtain ⟨χ, ho, he⟩ := exists_orthogonal_repair_direction σ hn
  exact ⟨χ, ho, fun hr => h (he.mpr hr)⟩

example (σ : State (a × b))
    (h : ∀ χ : State (a × b), σ.matrix * χ.matrix = 0 → MixedRayRepair σ χ) :
    SchmittSutterNear σ :=
  (schmittSutterNear_iff_orthogonal σ).mpr h

#print axioms repairSupport_fixes
#print axioms repairSupport_floor
#print axioms exists_repair_complement
#print axioms mixedRepair_to_orthogonal_ray
#print axioms mixedRepair_to_orthogonal_ray_of_distance
#print axioms MixedRepair.trans
#print axioms exists_orthogonal_repair_direction
#print axioms schmittSutterNear_iff_orthogonal
