import D5ActualOriginalWireEndFaceIntertwines
import D5ActualRelativeTensorCenterFaceLinear

/-! Actual nonempty Čech intersections and their exact linear face
after the first arc. The next base is the literal Surface(c), and
the old face is not replaced by a chosen map with the same rank. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcScalarSquare HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}} {m : ℕ}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

def actualOriginalArcOpenEndSurfaceAlgebra (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (W : X.Opens) (T : X.Modules) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
    Algebra (Surface c) (Base K ⊗[B₀] NativeActualEndOnOpen T W) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : Algebra B₀ (NativeActualEndOnOpen T W) :=
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) W T
  exact nativeActualRelativeTensorSurfaceAlgebra (originalArcTargetEquiv_overDisk c i hi)
    (actualOriginalWireOpenEndScalar π W T) (actualOriginalWireOpenEndScalar_central π W T)

def actualOriginalArcNonemptyEndFace
    (c i : K) (hi : i ^ 2 = -1) (π : X ⟶ Spec (CommRingCat.of W₀))
    {U : Fin m → X.Opens} {T : X.Modules} (P : NativeActualCechLocalizedFaces U T)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (h : s ⊆ t) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
      nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
    letI : ∀ v, Algebra (Surface c) (Base K ⊗[B₀] NativeActualCechEndSlot U T v) := fun v =>
      actualOriginalArcOpenEndSurfaceAlgebra c i hi π (nativeAtlasFiniteIntersection U v) T
    (Base K ⊗[B₀] NativeActualCechEndSlot U T s) →ₗ[Surface c]
      (Base K ⊗[B₀] NativeActualCechEndSlot U T t) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  letI : ∀ v, Algebra B₀ (NativeActualCechEndSlot U T v) := fun v =>
    nativeActualEndOnOpenBaseAlgebra (originalWireGammaCartan π) (nativeAtlasFiniteIntersection U v) T
  exact nativeActualRelativeTensorSurfaceLinearFace (originalArcTargetEquiv_overDisk c i hi)
    (actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U s) T)
    (actualOriginalWireOpenEndScalar π (nativeAtlasFiniteIntersection U t) T)
    ((P.nonemptyRestrictions (originalWireGammaCartan π)).restrict hs h)
    (actualOriginalWireNonemptyFace_intertwines π P hs h)
    (actualOriginalWireOpenEndScalar_central π (nativeAtlasFiniteIntersection U s) T)
    (actualOriginalWireOpenEndScalar_central π (nativeAtlasFiniteIntersection U t) T)

#print axioms actualOriginalArcOpenEndSurfaceAlgebra
#print axioms actualOriginalArcNonemptyEndFace
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
