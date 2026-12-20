import Decoupling.LOCC.RepairOracleReadout
import Decoupling.LOCC.RepairOraclePrepare

open QIT Matrix
namespace Decoupling.LOCC

variable {a b c d I : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d] [Fintype I] [DecidableEq I]

example {k : ℕ} (ρ : State I) (F : I → Channel (a × b) (c × d))
    (hF : ∀ i, BellRealizable k (F i)) :
    ∃ G : Channel (a × b) (c × d), BellRealizable k G ∧
      ∀ M, G.map M = ∑ i, ρ.matrix i i • (F i).map M := by
  obtain ⟨C, hc, hm⟩ := oracleReadout F hF
  refine ⟨C.comp (oraclePrepare a b ρ), ?_, fun M ↦ ?_⟩
  · simpa using (oraclePrepare_realizable a b ρ).thenChannel hc
  change C.map ((oraclePrepare a b ρ).map M) = _
  simp only [hm, oraclePrepare_map, map_smul]

#print axioms oracleReadout

end Decoupling.LOCC
