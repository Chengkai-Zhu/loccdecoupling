import Decoupling.LOCC.FlagInstrument

open scoped BigOperators ComplexOrder MatrixOrder unitInterval

open QIT

namespace Decoupling.LOCC

noncomputable section

/-- `√c` times the projector onto the flag sector `x` of Alice's qutrit string. -/
example (n b : ℕ) (c : ℝ) (x : Fin n → Fin 2)
    (s a : Prod (QutritString n) (BellHalf b)) :
    flagKraus c x s a =
      ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags a.1 = x ∧ s = a then (1 : ℂ) else 0) := rfl

/-- One branch: keep the flag sector `x` with probability weight `c`. -/
example (n b : ℕ) (c : ℝ) (x : Fin n → Fin 2) :
    flagBranch (b := b) c x = MatrixMap.ofKraus (fun _ : Unit => flagKraus (b := b) c x) := rfl

/-- The flag pinching channel `X ↦ ∑ x, P_x X P_x`. -/
example (n b : ℕ) :
    (flagPinching n b).map = MatrixMap.ofKraus (fun x : Fin n → Fin 2 => flagKraus (1 : ℝ) x) :=
  rfl

/-- Entrywise action of the pinching channel: it keeps the flag-block-diagonal part. -/
example {n b : ℕ} (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (s s' : Prod (QutritString n) (BellHalf b)) :
    (flagPinching n b).map X s s' =
      X s s' * (if stringFlags s.1 = stringFlags s'.1 then (1 : ℂ) else 0) :=
  flagPinching_apply X s s'

/-- On matrices that are block-diagonal with respect to the flag sectors (in
particular on the flagged inputs) the pinching channel acts as the identity. -/
example {n b : ℕ} (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (hX : ∀ s s' : Prod (QutritString n) (BellHalf b),
      stringFlags s.1 ≠ stringFlags s'.1 → X s s' = 0) :
    (flagPinching n b).map X = X :=
  flagPinching_apply_of_flagBlockDiagonal X hX

/-- Alice's first instrument: read the flags `x`, then draw `y` with weight
`w x y` and the bit string `z` uniformly. -/
example (n b : ℕ) (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1) :
    FiniteInstrument (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))
      ((Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) :=
  flagChoiceInstrument n b w hw hsum

/-- The branches of `flagChoiceInstrument` are the flag branches. -/
example {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (o : (Fin n → Fin 2) × (Fin n → Fin 2) × (Fin n → Fin 2)) :
    (flagChoiceInstrument n b w hw hsum).branch o = flagBranch (w o.1 o.2.1 * zWeight n) o.1 :=
  flagChoiceInstrument_branch w hw hsum o

/-- The total channel of `flagChoiceInstrument` is the flag pinching. -/
example (n b : ℕ) (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1) :
    (flagChoiceInstrument n b w hw hsum).total = flagPinching n b :=
  flagChoiceInstrument_total n b w hw hsum

/-- Forgetting the outcome is the identity on flag-block-diagonal inputs. -/
example {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (X : CMatrix (Prod (QutritString n) (BellHalf b)))
    (hX : ∀ s s' : Prod (QutritString n) (BellHalf b),
      stringFlags s.1 ≠ stringFlags s'.1 → X s s' = 0) :
    (∑ o, (flagChoiceInstrument n b w hw hsum).branch o) X = X :=
  flagChoiceInstrument_sum_apply_of_flagBlockDiagonal w hw hsum X hX

/-- The specification's choice `total := Channel.idChannel _` is unprovable:
whenever `s` and `s'` lie in different flag sectors, the sum of the branches
kills the matrix unit `|s⟩⟨s'|` while the identity keeps it. -/
example {n b : ℕ} (w : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) (hsum : ∀ x, ∑ y, w x y = 1)
    (s s' : Prod (QutritString n) (BellHalf b)) (h : stringFlags s.1 ≠ stringFlags s'.1) :
    (∑ o, (flagChoiceInstrument n b w hw hsum).branch o) ≠
      (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map :=
  flagChoiceInstrument_sum_ne_idChannel w hw hsum s s' h

/-- There are basis states of Alice's register in different flag sectors (for
`n = 1`, `b = 0`). -/
example :
    ∃ s s' : Prod (QutritString 1) (BellHalf 0), stringFlags s.1 ≠ stringFlags s'.1 :=
  exists_different_flags

/-- T3c: the branch acts on Alice's register only. -/
example (n b : ℕ) (c : ℝ) (x : Fin n → Fin 2)
    (Ψ : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) → ℂ)
    (s t : Prod (QutritString n) (BellHalf b)) :
    (∑ a, flagKraus c x s a * Ψ (a, t)) =
      ((Real.sqrt c : ℝ) : ℂ) * (if stringFlags s.1 = x then Ψ (s, t) else 0) :=
  flagKraus_apply c x Ψ s t

/-- T3e: on the flagged inputs the branch keeps only its own flag sector. -/
example (n b : ℕ) (c : ℝ) (x x' : Fin n → Fin 2)
    (s t : Prod (QutritString n) (BellHalf b)) :
    (∑ a, flagKraus c x' s a * flaggedBellAmp n x b (a, t)) =
      if x' = x then ((Real.sqrt c : ℝ) : ℂ) * flaggedBellAmp n x b (s, t) else 0 :=
  flagKraus_flaggedBellAmp c x x' s t

/-- T3d: the branch tensored with the identity on Bob's register, on a cross matrix. -/
example (n b : ℕ) (c : ℝ) (x : Fin n → Fin 2)
    (Ψ Ψ' : Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b)) → ℂ) :
    MatrixMap.kron (flagBranch c x)
        (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map
      (crossMatrix Ψ Ψ') =
      crossMatrix
        (fun p => ∑ a, flagKraus c x a p.1 * Ψ (a, p.2))
        (fun p => ∑ a, flagKraus c x a p.1 * Ψ' (a, p.2)) :=
  prodIdRight_apply_cross c x Ψ Ψ'

/-- The flagged input is block-diagonal with respect to Alice's flag sectors. -/
example (n : ℕ) (x : Fin n → Fin 2) (b : ℕ) :
    ∀ p p' : Prod (Prod (QutritString n) (BellHalf b))
        (Prod (QutritString n) (BellHalf b)),
      stringFlags p.1.1 ≠ stringFlags p'.1.1 →
        crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n x b) p p' = 0 :=
  crossMatrix_flaggedBellAmp_flagBlockDiagonal n x b

/-- The pinching tensored with the identity on Bob's register is the identity on
operators that are block-diagonal with respect to Alice's flag sectors. -/
example {n b : ℕ}
    (X : CMatrix (Prod (Prod (QutritString n) (BellHalf b))
      (Prod (QutritString n) (BellHalf b))))
    (hX : ∀ p p' : Prod (Prod (QutritString n) (BellHalf b))
        (Prod (QutritString n) (BellHalf b)),
      stringFlags p.1.1 ≠ stringFlags p'.1.1 → X p p' = 0) :
    MatrixMap.kron (flagPinching n b).map
        (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map X = X :=
  kron_flagPinching_idChannel_apply_of_flagBlockDiagonal X hX

/-- The deterministic choice law: the outcome flags are the input flags. -/
private def detW {n : ℕ} (x y : Fin n → Fin 2) : ℝ := if x = y then 1 else 0

private theorem detW_nonneg {n : ℕ} (x y : Fin n → Fin 2) : 0 ≤ detW x y := by
  unfold detW
  split_ifs <;> norm_num

private theorem detW_sum {n : ℕ} (x : Fin n → Fin 2) : ∑ y, detW x y = 1 := by
  simp [detW]

/-- Regression: the instrument with the deterministic choice law has the flag
pinching as its total channel. -/
example (n b : ℕ) :
    (flagChoiceInstrument n b detW detW_nonneg detW_sum).total = flagPinching n b :=
  flagChoiceInstrument_total n b detW detW_nonneg detW_sum

/-- Regression: with the deterministic law, the outcome `(x, y, z)` has branch
weight `zWeight n` when `y = x` and `0` otherwise. -/
example (n b : ℕ) (x y z : Fin n → Fin 2) :
    (flagChoiceInstrument n b detW detW_nonneg detW_sum).branch (x, (y, z)) =
      flagBranch (if x = y then zWeight n else 0) x := by
  rw [flagChoiceInstrument_branch]
  simp [detW]

/-- Regression: forgetting the outcome is the identity on the identity matrix,
which is block-diagonal with respect to every flag partition. -/
example (n b : ℕ) :
    (∑ o, (flagChoiceInstrument n b detW detW_nonneg detW_sum).branch o)
        (1 : CMatrix (Prod (QutritString n) (BellHalf b))) = 1 :=
  flagChoiceInstrument_sum_apply_of_flagBlockDiagonal detW detW_nonneg detW_sum 1
    (fun s s' h => by
      rw [Matrix.one_apply, ite_eq_right]
      intro heq
      exact h (by rw [heq]))

/-- Regression: the pinching tensored with the identity on Bob's register is the
identity on the flagged input. -/
example (n : ℕ) (x : Fin n → Fin 2) (b : ℕ) :
    MatrixMap.kron (flagPinching n b).map
        (Channel.idChannel (Prod (QutritString n) (BellHalf b))).map
        (crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n x b)) =
      crossMatrix (flaggedBellAmp n x b) (flaggedBellAmp n x b) :=
  kron_flagPinching_idChannel_apply_of_flagBlockDiagonal _
    (crossMatrix_flaggedBellAmp_flagBlockDiagonal n x b)

/-- Regression: at the basis states exhibited by `exists_different_flags`, the
pinching kills the matrix unit `|s⟩⟨s'|`. -/
example :
    ∃ s s' : Prod (QutritString 1) (BellHalf 0),
      stringFlags s.1 ≠ stringFlags s'.1 ∧
        (flagPinching 1 0).map (Matrix.single s s' (1 : ℂ)) s s' = 0 := by
  obtain ⟨s, s', h⟩ := exists_different_flags
  refine ⟨s, s', h, ?_⟩
  rw [flagPinching_apply]
  simp [h]

/-- Regression: the random bit string weight at `n = 1` is one half, and the
two bit strings of length one form a probability distribution. -/
example : zWeight 1 = 1 / 2 ∧ (∑ _z : Fin 1 → Fin 2, zWeight 1) = 1 := by
  constructor
  · norm_num [zWeight]
  · simp [zWeight]

end

end Decoupling.LOCC
