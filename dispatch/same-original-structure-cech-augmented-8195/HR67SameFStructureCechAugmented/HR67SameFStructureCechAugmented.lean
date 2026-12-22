import HR67SameFStructureCechBaseAugmentation
import HR67SameFStructureCechPositiveExact

/-! The actual R-augmented signed structure Čech complex on the
original finite cover. Its only remaining cohomological input is
vanishing of the actual canonical-sheaf cochains on that same cover. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)
  {L : X.Modules} (e : nativeStructureModule X ≅ L)

theorem nativeSameFStructureCech_augmentedOfCanonical
    (topIso : IsIso f.appTop) (cover : (⨆ i, U i) = ⊤)
    (hω : letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
      let Dω := nativeSameFCechSectionRestrictions f U L
      ∀ n, Subsingleton (Coh (delta Dω.asStrict.edges n) (delta Dω.asStrict.edges (n+1)))) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
    Augmented (M := fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1))
      (nativeSameFStructureCechBaseAugmentation f U) (delta DO.asStrict.edges 0)
      (fun n => delta DO.asStrict.edges (n+1)) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  change Augmented (M := fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1))
    (nativeSameFStructureCechBaseAugmentation f U) (delta DO.asStrict.edges 0)
    (fun n => delta DO.asStrict.edges (n+1))
  obtain ⟨inj, ex0⟩ := nativeSameFStructureCechBaseAugmentation_exact f U topIso cover
  exact ⟨inj, ex0, nativeSameFStructureCech_positiveExactOfCanonical f U e 0 (hω 0),
    fun n => nativeSameFStructureCech_positiveExactOfCanonical f U e (n+1) (hω (n+1))⟩

#print axioms nativeSameFStructureCech_augmentedOfCanonical
end HigherReconstruction.D5ActualAffine
end
