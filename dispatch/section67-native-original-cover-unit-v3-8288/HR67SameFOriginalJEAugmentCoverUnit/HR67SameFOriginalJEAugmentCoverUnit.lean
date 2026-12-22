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
  have hj : (nativeSameFOriginalJEAugmentCover f U e cover).j = nativeSameFOriginalCoverJ f U := by
    unfold nativeSameFOriginalJEAugmentCover
    generalize nativeSameFOriginalCoverJ_exact f U cover = h
    rcases h with ⟨_, _⟩
    rfl
  let a := algebraMap R (NativeSameFGlobalSectionRing X) r
  change (nativeSameFOriginalJEAugmentCover f U e cover).j a =
    nativeSameFStructureCechBaseAugmentation f U r
  calc
    _ = nativeSameFOriginalCoverJ f U a := LinearMap.congr_fun hj a
    _ = _ := (nativeSameFStructureCechBaseAugmentation_factor f U r).symm

#print axioms nativeSameFOriginalJEAugmentCover_unit_apply
end HigherReconstruction.D5ActualAffine
end
