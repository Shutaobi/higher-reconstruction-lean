import D5ActualSameOriginalCechGlobalEndRing
import D5ActualPulledOriginalMarkCech

/-! The global End ring equivalence sends the projector glued from
the original j,p on the first pullback to the projector glued from
those same j,p on the second. There is no supplied global target e₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}

theorem globalEndRingEquiv_preserves_oldMark
    (C : NativeActualSameOriginalCechComparison W L η₁ η₂) (a : B →+* chartRing (⊤ : Y.Opens))
    (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
    (cover : (⨆ k, L k) = ⊤)
    (overlap₁ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (overlap₂ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₂ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    C.globalEndRingEquiv a P Q cover overlap₂ overlap₁
      (actualPulledOriginalMark_global η₁ C.same C.first j p P a cover overlap₁) =
    actualPulledOriginalMark_global η₂ C.same C.second j p Q a cover overlap₂ := by
  apply Q.originalEntry_injective a cover overlap₂
  funext s
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  let e := C.slotRing s.val hs
  let e₁ := actualPulledOriginalMark_global η₁ C.same C.first j p P a cover overlap₁
  let e₂ := actualPulledOriginalMark_global η₂ C.same C.second j p Q a cover overlap₂
  change evalLinear (nativeActualCechZeroOpen L s) V₂ (C.globalEndRingEquiv a P Q cover overlap₂ overlap₁ e₁) =
    evalLinear (nativeActualCechZeroOpen L s) V₂ e₂
  have read := C.globalEndRingEquiv_reads a P Q cover overlap₂ overlap₁ e₁ s
  have r₁ := actualPulledOriginalMark_global_reads η₁ C.same C.first j p P a cover overlap₁ s
  have r₂ := actualPulledOriginalMark_global_reads η₂ C.same C.second j p Q a cover overlap₂ s
  have pull := actualSameOriginalAffineEndRingEquivOnOpen_preserves_mark
    (nativeAtlasFiniteIntersection W s.val) j p η₁ η₂ (C.first s.val hs) (C.second s.val hs) (C.same s.val)
  exact read.trans ((congrArg e r₁).trans (pull.trans r₂.symm))

#print axioms globalEndRingEquiv_preserves_oldMark
end HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
end
