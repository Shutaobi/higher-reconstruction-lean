import HigherReconstruction.JFCover
import HigherReconstruction.HR67SameFCrepantMurayamaFrameIso
import HigherReconstruction.HR67SameFOriginalJEAugmentVanishingRead

/-! The legacy one-curve Sections input built from the actual original f
and U. Its canonical row uses the same crepant frame as 9115, its global
algebra uses the actual structure sections, and its generic map is the
literal pullback along the supplied generic point over Spec Frac(R).
The Murayama field is exactly the positive cohomology of that same
canonical row. This does not realize a derived functor or produce the
Van den Bergh choice of modifying summand. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory NativeActualRelativeSectionUnit
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R] {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)
  (ε : Spec (NativeSameFFractionRing R) ⟶ X)
  (genericSquare : ε ≫ f = Spec.map (nativeSameFFractionMap R))
  (finite : letI : Algebra R (NativeSameFGlobalSectionRing X) :=
      nativeSameFGlobalStructureAlgebra f
    Module.Finite R (NativeSameFGlobalSectionRing X))
  (genericInjective : Function.Injective ε.appTop.hom)
  {omegaB : (Spec R).Modules} {P omegaX : X.Modules}
  (eB : nativeStructureModule (Spec R) ≅ omegaB)
  (eta : NativeActualRelativeSectionUnit f omegaB P)
  (hEta : eta.IsCanonicalPullbackUnit) (nu : P ≅ omegaX)

def nativeSameFCrepantMurayamaOriginalSections (cover : (⨆ i, U i) = ⊤) :
    HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Sections R := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
    nativeSameFSectionSlotModule f U omegaX
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let g : NativeSameFGlobalSectionRing X →ₐ[R] FractionRing (R : Type u) :=
    nativeSameFGenericSectionRead f ε genericSquare
  have hg : Function.Injective g :=
    (nativeSameFGenericSectionRead_injective_iff f ε genericSquare).2 genericInjective
  exact {
    A := NativeSameFGlobalSectionRing X
    ring := inferInstance
    algebra := nativeSameFGlobalStructureAlgebra f
    finite := finite
    e := g
    inject := hg
    E := Slots (NativeSameFSectionSlot U (nativeStructureModule X)) 0
    W := Slots (NativeSameFSectionSlot U omegaX) 0
    F := fun n => Slots (NativeSameFSectionSlot U (nativeStructureModule X)) (n+1)
    G := fun n => Slots (NativeSameFSectionSlot U omegaX) (n+1)
    ae := inferInstance
    aw := inferInstance
    af := fun n => inferInstance
    ag := fun n => inferInstance
    me := inferInstance
    mw := inferInstance
    mf := fun n => inferInstance
    mg := fun n => inferInstance
    X := nativeSameFOriginalJEAugmentCover f U
      (nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu) cover }

theorem nativeSameFCrepantMurayamaOriginalSections_murayama_iff
    (cover : (⨆ i, U i) = ⊤) :
    (nativeSameFCrepantMurayamaOriginalSections f U ε genericSquare finite genericInjective
      eB eta hEta nu cover).Murayama ↔
      (letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
          nativeSameFSectionSlotModule f U omegaX
       let D := nativeSameFCechSectionRestrictions f U omegaX
       ∀ n, Subsingleton (Coh (delta D.asStrict.edges n) (delta D.asStrict.edges (n+1)))) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U omegaX s) :=
    nativeSameFSectionSlotModule f U omegaX
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let e := nativeSameFCrepantMurayamaFrameIso f eB eta hEta nu
  change (nativeSameFOriginalJEAugmentCover f U e cover).vanishing ↔ _
  exact nativeSameFOriginalJEAugmentCover_vanishing_iff f U e cover

#print axioms nativeSameFCrepantMurayamaOriginalSections
#print axioms nativeSameFCrepantMurayamaOriginalSections_murayama_iff
end HigherReconstruction.D5ActualAffine
end
