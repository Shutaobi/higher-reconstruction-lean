import HigherReconstruction.HR67SameFOriginalJEAugmentCoverSameRows

/-! The old vanishing field and the existing actual canonical row's
positive Coh premises are the same condition. In particular, this is
not a producer of either of those equivalent premises. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

theorem nativeSameFOriginalJEAugmentCover_vanishing_iff {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let DL := nativeSameFCechSectionRestrictions f U L
    (nativeSameFOriginalJEAugmentCover f U e cover).vanishing ↔
      ∀ n, Subsingleton (Coh (delta DL.asStrict.edges n) (delta DL.asStrict.edges (n+1))) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let C := nativeSameFOriginalJEAugmentCover f U e cover
  let DL := nativeSameFCechSectionRestrictions f U L
  have h := nativeSameFOriginalJEAugmentCover_sameRows f U e cover
  have hw₀ : C.w₀ = delta DL.asStrict.edges 0 := h.2.2.1
  have hw : C.w = fun n => delta DL.asStrict.edges (n+1) := funext h.2.2.2
  change (∀ n, Subsingleton (positive C.w₀ C.w n)) ↔
    ∀ n, Subsingleton (Coh (delta DL.asStrict.edges n) (delta DL.asStrict.edges (n+1)))
  rw [hw₀, hw]
  constructor
  · intro h n
    cases n with
    | zero => exact h 0
    | succ n => exact h (n+1)
  · intro h n
    cases n with
    | zero => exact h 0
    | succ n => exact h (n+1)

#print axioms nativeSameFOriginalJEAugmentCover_vanishing_iff
end HigherReconstruction.D5ActualAffine
end
