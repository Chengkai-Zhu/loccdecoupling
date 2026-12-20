import Decoupling.Achievability.ControlAction

open QIT Matrix Decoupling.LOCC
namespace Decoupling.Achievability

example (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    BellRealizable 0 (unitaryChannel (Matrix.kronecker U.val (1 : CMatrix (Fin 3)))
      (Matrix.kronecker_mem_unitary U.property (one_mem _))) :=
  product_conjugation_free U.val (1 : CMatrix (Fin 3)) U.property (one_mem _)

#print axioms product_conjugation_free
#print axioms cut_action

end Decoupling.Achievability
