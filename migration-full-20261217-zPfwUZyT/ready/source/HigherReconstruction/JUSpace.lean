import HigherReconstruction.JUReduced

/-!
The Čech chart has T definitionally equal to R, but Lean keeps the chart projection
opaque during typeclass search. Use its canonical scalars only inside the adapters.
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

namespace CompletedLD

abbrev Dual := (supportChart φ Q res).H →ₗ[(supportChart φ Q res).T] H.E

def dualModule : Module R (Dual φ Q res H) :=
  (inferInstance : Module (supportChart φ Q res).T (Dual φ Q res H))

attribute [local instance] dualModule

theorem dualTower : IsScalarTower k R (Dual φ Q res H) :=
  (inferInstance : IsScalarTower k (supportChart φ Q res).T (Dual φ Q res H))

theorem central_apply (r : R) (v : Dual φ Q res H) (h : (supportChart φ Q res).H) :
    (r • v) h = r • v h := rfl

#print axioms dualModule
#print axioms dualTower
#print axioms central_apply
end CompletedLD
end HigherReconstruction.PeifferBar.Adjoined.Modifying
