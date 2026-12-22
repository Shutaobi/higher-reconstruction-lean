import HigherReconstruction.HR67SameFOriginalJEAugmentCover

/-! The two named rows of the assembled original Cover are the actual
signed structure/canonical rows, as bundled linear maps. No
quasi-isomorphism or vanishing is used to compare the maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech

universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} {m : ℕ}
  (f : X ⟶ Spec R) (U : Fin m → X.Opens)

theorem nativeSameFOriginalJEAugmentCover_sameRows {L : X.Modules}
    (e : nativeStructureModule X ≅ L) (cover : (⨆ i, U i) = ⊤) :
    letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
    letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
    letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
      nativeSameFSectionSlotModule f U (nativeStructureModule X)
    let C := nativeSameFOriginalJEAugmentCover f U e cover
    let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
    let DL := nativeSameFCechSectionRestrictions f U L
    (C.d₀ = delta DO.asStrict.edges 0) ∧
      (∀ n, C.d n = delta DO.asStrict.edges (n+1)) ∧
      (C.w₀ = delta DL.asStrict.edges 0) ∧
      (∀ n, C.w n = delta DL.asStrict.edges (n+1)) := by
  letI : Algebra R (NativeSameFGlobalSectionRing X) := nativeSameFGlobalStructureAlgebra f
  letI : ∀ s, Module R (NativeSameFSectionSlot U L s) := nativeSameFSectionSlotModule f U L
  letI : ∀ s, Module R (NativeSameFSectionSlot U (nativeStructureModule X) s) :=
    nativeSameFSectionSlotModule f U (nativeStructureModule X)
  let DO := nativeSameFCechSectionRestrictions f U (nativeStructureModule X)
  let DL := nativeSameFCechSectionRestrictions f U L
  change ((nativeSameFOriginalJEAugmentCover f U e cover).d₀ = delta DO.asStrict.edges 0) ∧
    (∀ n, (nativeSameFOriginalJEAugmentCover f U e cover).d n = delta DO.asStrict.edges (n+1)) ∧
    ((nativeSameFOriginalJEAugmentCover f U e cover).w₀ = delta DL.asStrict.edges 0) ∧
    (∀ n, (nativeSameFOriginalJEAugmentCover f U e cover).w n = delta DL.asStrict.edges (n+1))
  first
  | exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩
  | unfold nativeSameFOriginalJEAugmentCover
    generalize nativeSameFOriginalCoverJ_exact f U cover = h
    rcases h with ⟨_, _⟩
    exact ⟨rfl, fun _ => rfl, rfl, fun _ => rfl⟩

#print axioms nativeSameFOriginalJEAugmentCover_sameRows
end HigherReconstruction.D5ActualAffine
end
