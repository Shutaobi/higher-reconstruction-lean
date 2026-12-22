import HigherReconstruction.HR67SameFOriginalJEAugmentVanishingRead
import HigherReconstruction.HR67SameFOriginalJEAugmentCoverUnit
import HR67SameFStructureCechAugmented

/-! Compare the existing native augmentation with the assembled Cover's
literal resolves field. The terminal consumes the same e, cover, top map
and vanishing premise; it creates no geometric or derived comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

theorem nativeSameFOriginalJEAugmentCover_resolves_iff {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
    (nativeSameFOriginalJEAugmentCover f U e cover).resolves ↔
      Augmented (M := fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1))
        (nativeSameFStructureCechBaseAugmentation f U) (delta DO.asStrict.edges 0)
        (fun n => delta DO.asStrict.edges (n+1)) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let C := nativeSameFOriginalJEAugmentCover f U e cover
  let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  have h := nativeSameFOriginalJEAugmentCover_sameRows f U e cover
  have hi : C.unitSection = nativeSameFStructureCechBaseAugmentation f U :=
    LinearMap.ext (nativeSameFOriginalJEAugmentCover_unit_apply f U e cover)
  have hd₀ : C.d₀ = delta DO.asStrict.edges 0 := h.1
  have hd : C.d = fun n => delta DO.asStrict.edges (n+1) := funext h.2.1
  change Augmented C.unitSection C.d₀ C.d ↔
    Augmented (M := fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1))
      (nativeSameFStructureCechBaseAugmentation f U) (delta DO.asStrict.edges 0)
      (fun n => delta DO.asStrict.edges (n+1))
  rw [hi, hd₀, hd]

theorem nativeSameFOriginalJEAugmentCover_resolves_ofVanishing {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) (topIso : IsIso f.appTop)
    (hω :
      letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
      letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
      letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
        nativeSameFSectionSlotModule f U (nativeStructureModule X)
      (nativeSameFOriginalJEAugmentCover f U e cover).vanishing) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    (nativeSameFOriginalJEAugmentCover f U e cover).resolves := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  exact (nativeSameFOriginalJEAugmentCover_resolves_iff f U e cover).mpr
    (nativeSameFStructureCech_augmentedOfCanonical f U e topIso cover
      ((nativeSameFOriginalJEAugmentCover_vanishing_iff f U e cover).mp hω))

#print axioms nativeSameFOriginalJEAugmentCover_resolves_iff
#print axioms nativeSameFOriginalJEAugmentCover_resolves_ofVanishing
end HigherReconstruction.D5ActualAffine
end
