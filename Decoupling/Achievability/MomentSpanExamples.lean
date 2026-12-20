import Decoupling.Achievability.MomentSpan

open QIT QIT.TensorPower Decoupling.Representation Decoupling.Achievability

example {r n s : ℕ} {D : Mat r} {C : PolarControl r}
    (X Y : CMatrix (EIndex r n s D C))
    (h : Matrix.kronecker X (1 : CMatrix (Word r s)) * Wmat r n s D C =
      Matrix.kronecker Y (1 : CMatrix (Word r s)) * Wmat r n s D C) : X = Y := by
  obtain ⟨G, hG⟩ := Moment.exists_columns_inverse n s D C
  simpa only [hG] using congrArg G h

#print axioms Decoupling.Achievability.Moment.exists_columns_inverse
#print axioms Decoupling.Achievability.Moment.exists_reconstruction
