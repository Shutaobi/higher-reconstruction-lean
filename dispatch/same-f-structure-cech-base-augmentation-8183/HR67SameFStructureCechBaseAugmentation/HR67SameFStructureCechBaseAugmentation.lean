import HigherReconstruction.HR67SameFCechZeroGluing

/-! The literal scalar-unit augmentation on the same structure Čech
cover. Before the top isomorphism it is still the actual restriction of
f's base ring map; the top isomorphism makes it exact in degree zero. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

def nativeSameFStructureCechBaseAugmentation :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    R →ₗ[R] Slots (NativeSameFSectionSlot U (nativeStructureModule X)) 0 := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  refine augmentation (B := R) (E := NativeSameFSectionSlot U (nativeStructureModule X))
    (fun s => ?_)
  let W := nativeActualCechZeroOpen U s
  let q := nativeActualOpenBaseScalar (nativeActualContractionGammaHom f) W
  exact {
    toFun := q
    map_add' := q.map_add
    map_smul' := fun r x => by
      change q (r*x) = q r * q x
      exact q.map_mul r x }

theorem nativeSameFStructureCechBaseAugmentation_factor (r : R) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    nativeSameFStructureCechBaseAugmentation f U r =
      nativeSameFCechGlobalRestriction f U (nativeStructureModule X)
        (nativeActualContractionGammaHom f r) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  funext s
  exact (nativeSameFCechGlobalRestriction_apply f U (nativeStructureModule X)
    (nativeActualContractionGammaHom f r) s).symm

theorem nativeSameFStructureCechBaseAugmentation_exact (topIso : IsIso f.appTop)
    (cover : (⨆ i, U i) = ⊤) :
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    Function.Injective (nativeSameFStructureCechBaseAugmentation f U) ∧
      Function.Exact (nativeSameFStructureCechBaseAugmentation f U)
        (delta (nativeSameFCechSectionRestrictions f U (nativeStructureModule X)).asStrict.edges 0) := by
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let Q : chartSections (⊤ : X.Opens) (nativeStructureModule X) →
      Slots (NativeSameFSectionSlot U (nativeStructureModule X)) 0 :=
    nativeSameFCechGlobalRestriction f U (nativeStructureModule X)
  let D := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  let a := nativeSameFStructureCechBaseAugmentation f U
  let e := nativeActualContractionGammaEquivOfTop f topIso
  change Function.Injective a ∧ Function.Exact a (delta D.asStrict.edges 0)
  have reads (r : R) : a r = Q (e r) :=
    (nativeSameFStructureCechBaseAugmentation_factor f U r).trans
      (congrArg Q (nativeActualContractionGammaEquivOfTop_reads f topIso r).symm)
  have hQ : Function.Injective Q ∧ Function.Exact Q (delta D.asStrict.edges 0) :=
    nativeSameFCechGlobalRestriction_exact f U (nativeStructureModule X) cover
  constructor
  · intro r t h
    exact e.injective (hQ.1 ((reads r).symm.trans (h.trans (reads t))))
  · intro v
    constructor
    · intro h
      obtain ⟨x, hx⟩ := (hQ.2 v).mp h
      obtain ⟨r, hr⟩ := e.surjective x
      exact ⟨r, (reads r).trans ((congrArg Q hr).trans hx)⟩
    · rintro ⟨r, hr⟩
      exact (hQ.2 v).mpr ⟨e r, (reads r).symm.trans hr⟩

#print axioms nativeSameFStructureCechBaseAugmentation_factor
#print axioms nativeSameFStructureCechBaseAugmentation_exact
end HigherReconstruction.D5ActualAffine
end
