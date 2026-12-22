import D5ActualOriginalWireNonemptyEndScalars

/-! The genuinely localized End face intertwines multiplication by
the actual old wire scalar. Its two presentations as a B-linear or
a wire-linear map have exactly the same localization map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {m : ℕ}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

theorem actualOriginalWireOpenEndScalar_asAlgebraMap
    (π : X ⟶ Spec (CommRingCat.of W₀)) (W : X.Opens) (T : X.Modules) (w : W₀) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
    letI : Algebra W₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (nativeActualContractionGammaHom π) W T
    actualOriginalWireOpenEndScalar π W T w = algebraMap W₀ (NativeActualEndOnOpen T W) w := by
  let a : W₀ →+* chartRing (⊤ : X.Opens) := nativeActualContractionGammaHom π
  letI : Algebra W₀ (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Algebra W₀ (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
  exact (nativeActualGlobalEnd_evalAlg (B:=W₀) a W T).commutes w

theorem actualOriginalWireNonemptyFace_intertwines
    (π : X ⟶ Spec (CommRingCat.of W₀)) {U : Fin m → X.Opens} {T : X.Modules}
    (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t)
    (w : W₀) (x : NativeActualCechEndSlot U T s) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
    (P.nonemptyRestrictions (originalWireGammaCartan π)).restrict hs h
        (actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U s) T w * x) =
      actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U t) T w *
        (P.nonemptyRestrictions (originalWireGammaCartan π)).restrict hs h x := by
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
  letI : ∀ v, Algebra W₀ (NativeActualCechEndSlot U T v) := fun v =>
    nativeActualEndOnOpenBaseAlgebra (nativeActualContractionGammaHom π) (nativeAtlasFiniteIntersection U v) T
  let f := (P.nonemptyRestrictions (nativeActualContractionGammaHom π)).restrict hs h
  rw [actualOriginalWireOpenEndScalar_asAlgebraMap, actualOriginalWireOpenEndScalar_asAlgebraMap]
  change f (algebraMap W₀ (NativeActualCechEndSlot U T s) w * x) =
    algebraMap W₀ (NativeActualCechEndSlot U T t) w * f x
  rw [← Algebra.smul_def w x, ← Algebra.smul_def w (f x)]
  exact f.map_smul w x

#print axioms actualOriginalWireOpenEndScalar_asAlgebraMap
#print axioms actualOriginalWireNonemptyFace_intertwines
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
