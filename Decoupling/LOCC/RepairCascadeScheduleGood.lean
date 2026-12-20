import Decoupling.LOCC.RepairCascadeSchedule

/-!
# Good words for the iterative repair

At level zero the site must be good. Every subsequent layer can repair
one bad subblock in each group.
-/

namespace Decoupling.LOCC

variable {f : ℕ → ℕ} {g : ℝ}

/-- Split the next word into consecutive subblocks. -/
def cascadeIndex (S : RepairCascadeSchedule f g) (i : ℕ) :
    Fin (S.B i) × Fin (S.m i) ≃ Fin (S.m (i+1)) :=
  finProdFinEquiv.trans (finCongr (S.m_succ i).symm)

/-- All but at most one subblock must be good at the preceding level. -/
def CascadeGood (S : RepairCascadeSchedule f g) :
    (i : ℕ) → (Fin (S.m i) → Fin 2) → Prop
  | 0, x => x = 0
  | i+1, x => ∀ j k : Fin (S.B i),
    ¬ CascadeGood S i (fun t => x (cascadeIndex S i (j,t))) →
    ¬ CascadeGood S i (fun t => x (cascadeIndex S i (k,t))) → j = k

end Decoupling.LOCC
