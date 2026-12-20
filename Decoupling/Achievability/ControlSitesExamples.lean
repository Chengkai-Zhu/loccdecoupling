import Decoupling.Achievability.ControlSites

open QIT Matrix
namespace Decoupling.Achievability

example (H : Fin 15 → CMatrix (Fin 3 × Fin 2)) (hh : ∀ l, (H l).IsHermitian) :
    (controlHamiltonian 7 H).IsHermitian :=
  controlHamiltonian_hermitian _ H hh

#print axioms siteMatrix_mul
#print axioms siteMatrix_adjoint
#print axioms siteMatrix_apply
#print axioms controlHamiltonian_hermitian

end Decoupling.Achievability
