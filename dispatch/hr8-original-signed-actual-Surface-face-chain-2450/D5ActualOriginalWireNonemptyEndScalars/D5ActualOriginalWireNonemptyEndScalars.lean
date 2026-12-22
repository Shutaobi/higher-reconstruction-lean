import D5ActualOriginalArcEndScalar
import D5ActualCechOriginalAugmentationAlg

/-! The old wire acts on every actual nonempty section of the same T
via the genuine contraction's global scalar and restriction. Neither
a new local scalar nor a rank-one substitute for T is chosen. -/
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

def actualOriginalWireOpenEndScalar
    (π : X ⟶ Spec (CommRingCat.of W₀)) (W : X.Opens) (T : X.Modules) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
    W₀ →ₐ[B₀] NativeActualEndOnOpen T W := by
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  exact (nativeActualGlobalEnd_evalAlg (originalWireGammaCartan π) W T).comp (originalWireEndScalar π T)

theorem actualOriginalWireOpenEndScalar_at_eval
    (π : X ⟶ Spec (CommRingCat.of W₀)) (W : X.Opens) (T : X.Modules) (w : W₀) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    actualOriginalWireOpenEndScalar π W T w = evalLinear W T (originalWireEndScalar π T w) := rfl

theorem actualOriginalWireOpenEndScalar_central
    (π : X ⟶ Spec (CommRingCat.of W₀)) (W : X.Opens) (T : X.Modules)
    (w : W₀) (u : NativeActualEndOnOpen T W) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
    actualOriginalWireOpenEndScalar π W T w * u = u * actualOriginalWireOpenEndScalar π W T w := by
  letI : Algebra W₀ (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) T
  letI : Algebra W₀ (NativeActualEndOnOpen T W) :=
    nativeActualEndOnOpenBaseAlgebra (nativeActualContractionGammaHom π) W T
  let ev := nativeActualGlobalEnd_evalAlg (nativeActualContractionGammaHom π) W T
  change ev (algebraMap W₀ (End T) w) * u = u * ev (algebraMap W₀ (End T) w)
  rw [ev.commutes]
  exact Algebra.commutes w u

theorem actualOriginalWireOpenEndScalar_nonemptyFace
    (π : X ⟶ Spec (CommRingCat.of W₀)) {U : Fin m → X.Opens} {T : X.Modules}
    (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) (w : W₀) :
    letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
    letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
    (P.nonemptyRestrictions (originalWireGammaCartan π)).restrict hs h
        (actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U s) T w) =
      actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U t) T w := by
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
  exact P.nonemptyRestrictions_reads_actualSheafEnd (originalWireGammaCartan π) hs h (originalWireEndScalar π T w)

#print axioms actualOriginalWireOpenEndScalar_at_eval
#print axioms actualOriginalWireOpenEndScalar_central
#print axioms actualOriginalWireOpenEndScalar_nonemptyFace
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
