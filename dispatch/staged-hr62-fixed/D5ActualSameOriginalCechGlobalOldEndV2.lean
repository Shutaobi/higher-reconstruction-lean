import D5ActualOriginalEndThroughActualCover
import D5ActualSameOriginalCechGlobalMark

/-! The global comparison intertwines all original End(U), so
every original labelled projector and arrow follows the same
actual section units on both paths. No relabelling or abstract
target-algebra identification is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}

theorem NativeActualRelativeSectionUnit.originalGlobalEndRingOnOpen_mark
    (η : NativeActualRelativeSectionUnit g U V₁) (W : X.Opens) (h : η.IsActualAffineBaseChange W)
    {L : Y.Opens} (same : g ⁻¹ᵁ W = L)
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    η.originalGlobalEndRingOnOpen W h same (p ≫ j) = actualPullbackOldAffineMarkOnOpen W j p η h same := by
  subst L
  exact η.originalEndRingOnAffine_reads_mark W h j p

theorem NativeActualRelativeSectionUnit.originalEndThroughActualCoverHom_mark
    (η : NativeActualRelativeSectionUnit g U V₁)
    (same : ∀ s, g ⁻¹ᵁ nativeAtlasFiniteIntersection W s = nativeAtlasFiniteIntersection L s)
    (base : ∀ s : Finset (Fin m), s.Nonempty → η.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s))
    (P : NativeActualCechLocalizedFaces L V₁) (a : B →+* chartRing (⊤ : Y.Opens))
    (cover : (⨆ k, L k) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (j : nativeStructureModule X ⟶ U) (p : U ⟶ nativeStructureModule X) :
    η.originalEndThroughActualCoverHom same base P a cover overlap (p ≫ j) =
      actualPulledOriginalMark_global η same base j p P a cover overlap := by
  apply P.originalEntry_injective a cover overlap
  funext s
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  exact (η.originalEndThroughActualCoverHom_reads same base P a cover overlap (p ≫ j) s).trans
    ((η.originalGlobalEndRingOnOpen_mark (nativeAtlasFiniteIntersection W s.val) (base s.val hs) (same s.val) j p).trans
      (actualPulledOriginalMark_global_reads η same base j p P a cover overlap s).symm)

namespace NativeActualSameOriginalCechComparison
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}

theorem globalEndRingEquiv_preserves_all_oldEnd
    (C : NativeActualSameOriginalCechComparison W L η₁ η₂) (a : B →+* chartRing (⊤ : Y.Opens))
    (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
    (cover : (⨆ k, L k) = ⊤)
    (overlap₁ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (overlap₂ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₂ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (f : End U) :
    C.globalEndRingEquiv a P Q cover overlap₂ overlap₁
      (η₁.originalEndThroughActualCoverHom C.same C.first P a cover overlap₁ f) =
    η₂.originalEndThroughActualCoverHom C.same C.second Q a cover overlap₂ f := by
  apply Q.originalEntry_injective a cover overlap₂
  funext s
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  let e := C.slotRing s.val hs
  let push₁ := η₁.originalEndThroughActualCoverHom C.same C.first P a cover overlap₁
  let push₂ := η₂.originalEndThroughActualCoverHom C.same C.second Q a cover overlap₂
  change evalLinear (nativeActualCechZeroOpen L s) V₂ (C.globalEndRingEquiv a P Q cover overlap₂ overlap₁ (push₁ f)) =
    evalLinear (nativeActualCechZeroOpen L s) V₂ (push₂ f)
  have read := C.globalEndRingEquiv_reads a P Q cover overlap₂ overlap₁ (push₁ f) s
  have r₁ := η₁.originalEndThroughActualCoverHom_reads C.same C.first P a cover overlap₁ f s
  have r₂ := η₂.originalEndThroughActualCoverHom_reads C.same C.second Q a cover overlap₂ f s
  have compare := η₁.originalGlobalEndRingOnOpen_compares η₂ (nativeAtlasFiniteIntersection W s.val)
    (C.first s.val hs) (C.second s.val hs) (C.same s.val) f
  exact read.trans ((congrArg e r₁).trans (compare.trans r₂.symm))

#print axioms NativeActualRelativeSectionUnit.originalGlobalEndRingOnOpen_mark
#print axioms NativeActualRelativeSectionUnit.originalEndThroughActualCoverHom_mark
#print axioms globalEndRingEquiv_preserves_all_oldEnd
end NativeActualSameOriginalCechComparison
end HigherReconstruction.D5ActualAffine
end
