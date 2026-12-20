import Decoupling.Achievability.OneDirectionSpectral

/-! On one retained qubit the negative frequency and one retained
excitation cancel exactly in the total generator. -/

open scoped Matrix
open QIT Decoupling.Representation

namespace Decoupling.Achievability

example (D : Mat 2) (C : PolarControl 2) (v : UnitVec 2) :
    genProjE 2 2 1 D C v (-1) * genProjE 2 2 1 D C v 0 = 0 :=
  genProjE_orthogonal 1 1 D C v (by decide) (by decide) (by decide)

example (D : Mat 2) (C : PolarControl 2) (v : UnitVec 2) :
    NvMat 2 2 1 D C v * Matrix.kronecker (genProjE 2 2 1 D C v (-1))
      (bidegMatHS 2 1 (projMat v.1) 1) = 0 := by
  simpa using NvMat_mul_joint 1 1 D C v (k := -1) (by decide) 1

#print axioms genProjE_orthogonal
#print axioms JvMat_isHermitian
#print axioms JvMat_mul_genProjE
#print axioms shiftMatE_eq_exp_JvMat
#print axioms NvMat_commute
#print axioms NvMat_mul_joint

end Decoupling.Achievability
