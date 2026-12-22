import HigherReconstruction.D5GeoIWSpecial
import HigherReconstruction.IHWitness

/-!
# Tag 0AAK on the prescribed reduced algebra: naturality is on Ext², not on choices of resolutions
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



/-- The named local-duality input. Only the two actions on the
actual reduced algebra are tested. The injective hull is fixed *before*
choosing this equivalence. No chain lift need be chosen compatibly. -/
structure LD where
  duality : ExtTarget φ Q ≃ₗ[k] ((supportChart φ Q res).H →ₗ[(supportChart φ Q res).T] H.E)
  right : letI := reducedScalars φ Q
          ∀ (a : D) (v : ExtTarget φ Q),
            duality (inducedBy R D (LinearMap.mulRight R a) v) =
              (duality v).comp ((supportChart φ Q res).rhs a)
  left : letI := reducedScalars φ Q
         ∀ (a : D) (v : ExtTarget φ Q),
           duality (inducedBy R D (LinearMap.mulLeft R a) v) =
             (duality v).comp ((supportChart φ Q res).lhs a)

namespace LD
variable {φ Q res H} (d : LD φ Q res H)

def calculated : LocalDuality φ Q res where
  E := H.E
  seed := H.seed
  ld := d.duality
  rightMul := by
    letI := reducedScalars φ Q
    intro a z hz x
    rw [← inducedBy_apply R D hz x]
    exact d.right a _
  leftMul := by
    letI := reducedScalars φ Q
    intro a z hz x
    rw [← inducedBy_apply R D hz x]
    exact d.left a _

theorem same_seed : d.calculated.seed = H.seed := rfl

#print axioms calculated
#print axioms same_seed
end LD

end HigherReconstruction.PeifferBar.Adjoined.Modifying

