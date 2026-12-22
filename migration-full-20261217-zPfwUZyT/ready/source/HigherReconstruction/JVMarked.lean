import HigherReconstruction.JVSupport
import HigherReconstruction.JUReduced

/-!
An explicit geometric lift of the disk variable in an arbitrary marked reduction.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame Odd Odd.ExtTwo Odd.ExtTwo.Free ResidueDual IsLocalRing
universe u
set_option maxRecDepth 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  {B D : Type u} [Ring B] [Algebra k B] [Ring D] [Algebra k D] [Algebra (O k) D]
  [IsScalarTower k (O k) D] (φ : Stable R M ≃ₐ[k] B) (Q : Parameter k B D)
  (res : Function.Surjective (algebraMap k (R ⧸ maximalIdeal R)))
  (H : Matlis.Hull.Witness k R)

namespace CechSupport

structure Lift where
  t : R
  mem : t ∈ maximalIdeal R
  marked : Q.q (φ (algebraMap R (Stable R M) t)) = Parameter.parameter k D

namespace Lift
variable {φ Q} (l : Lift φ Q)

theorem scalar :
    letI := reducedScalars φ Q
    algebraMap R D l.t = Parameter.parameter k D := l.marked

theorem radical [IsNoetherianRing R] [Module.Finite R M] :
    letI := reducedScalars φ Q
    (Module.annihilator R D ⊔ Ideal.span {l.t}).radical =
      (Module.annihilator R D ⊔ maximalIdeal R).radical := by
  letI := reducedScalars φ Q
  letI := reducedTower φ Q
  letI := CompletedLD.reduced_finite φ Q
  exact supported Q.basis l.scalar l.mem

#print axioms scalar
#print axioms radical
end Lift
end CechSupport
end HigherReconstruction.PeifferBar.Adjoined.Modifying
