import HigherReconstruction.HR67SameFOriginalJEAugmentCover
import HR67SameFStructureCechBaseAugmentation

/-! The unit of the original JEAugment.Cover is precisely the native
R-to-C⁰ map on the same f and U. No top isomorphism or higher
acyclicity is required to read the map itself. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

theorem nativeSameFOriginalJEAugmentCover_unit_apply {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) (r : R) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    (nativeSameFOriginalJEAugmentCover f U e cover).unitSection r =
      nativeSameFStructureCechBaseAugmentation f U r := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  change nativeSameFOriginalCoverJ f U (algebraMap R (NativeSameFGlobalSectionRing X) r) =
    nativeSameFStructureCechBaseAugmentation f U r
  exact (nativeSameFStructureCechBaseAugmentation_factor f U r).symm

#print axioms nativeSameFOriginalJEAugmentCover_unit_apply
end HigherReconstruction.D5ActualAffine
end
