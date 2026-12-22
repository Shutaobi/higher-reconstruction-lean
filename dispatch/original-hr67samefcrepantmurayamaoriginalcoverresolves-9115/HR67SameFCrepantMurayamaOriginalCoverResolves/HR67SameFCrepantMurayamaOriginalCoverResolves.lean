import HigherReconstruction.HR67SameFCrepantMurayamaFrameIso
import HigherReconstruction.HR67SameFGlobalStructureAppTopIso
import HR67SameFOriginalJEAugmentResolvesReadV2

/-! The native Čech cut for the original §7.8 derived structure unit.
The degree-zero argument uses the finite global sections, the actual
generic pullback and the normality of this base. The positive input is
Murayama's vanishing on the actual dualizing line of the same f, read
on this same cover. The ordinary frame is the exact chosen crepancy
comparison of 8854. The result is the literal old Cover.resolves,
not an independent construction of derived direct image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Height
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R]
  {m : ℕ} (f : X ⟶ Spec R) (U : Fin m → X.Opens)
  (ε : Spec (NativeSameFFractionRing R) ⟶ X)
  (genericSquare : ε ≫ f = Spec.map (nativeSameFFractionMap R))
  (normal : Normal R)
  (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra f
    Module.Finite R (NativeSameFGlobalSectionRing X))
  (genericInjective : Function.Injective ε.appTop.hom)
  {omegaB : (Spec R).Modules} {P omegaX : X.Modules}
  (eB : nativeStructureModule (Spec R) ≅ omegaB)
  (eta : NativeActualRelativeSectionUnit f omegaB P)
  (hEta : eta.IsCanonicalPullbackUnit) (nu : P ≅ omegaX)

include genericSquare normal finite genericInjective in
theorem nativeSameFCrepantMurayamaOriginalCover_resolves
    (cover : (⨆ i, U i) = ⊤)
    (hω : letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
        nativeSameFSectionSlotModule f U omegaX
      let D := nativeSameFCechSectionRestrictions f U omegaX
      ∀ n, Subsingleton (Coh (delta D.asStrict.edges n) (delta D.asStrict.edges (n+1)))) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
      nativeSameFSectionSlotModule f U omegaX
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    (nativeSameFOriginalJEAugmentCover f U
      (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu) cover).resolves := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
    nativeSameFSectionSlotModule f U omegaX
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let e := nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu
  have topIso : IsIso f.appTop :=
    nativeSameFGlobalStructureAppTop_isIso f ε genericSquare normal finite genericInjective
  exact (nativeSameFOriginalJEAugmentCover_resolves_iff f U e cover).mpr
    (nativeSameFStructureCech_augmentedOfCanonical f U e topIso cover hω)

#print axioms nativeSameFCrepantMurayamaOriginalCover_resolves
end HigherReconstruction.D5ActualAffine
end
