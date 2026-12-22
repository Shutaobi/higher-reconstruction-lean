import D5ActualOriginalArcEndScalar
import D5ActualEndFiniteFromOriginalWire

/-! Apply the original generating argument to the real wire and disk
scalar readbacks made by the actual first H⁰ End map. The assumption
is finiteness over the true old contraction target, not Cartan. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

theorem nativeActualOriginalArcEnd_finite
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (π' : Y ⟶ Spec (CommRingCat.of (Surface c)))
    (g : Y ⟶ X) (square : g ≫ π = π' ≫ Spec.map (CommRingCat.ofHom (wireToAffineArc c i hi)))
    (T : X.Modules) (T' : Y.Modules)
    (F : letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
         letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
         letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
         (Base K ⊗[B₀] End T) ≃ₐ[Base K] End T')
    (oldReads :
      letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
      letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
      ∀ r : chartRing (⊤ : X.Opens),
        F ((1 : Base K) ⊗ₜ[B₀] nativeActualGlobalEnd_scalarRingHom T r) =
          nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r))
    (finite :
      letI : Algebra W₀ (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) T
      Module.Finite W₀ (End T)) :
    letI : Algebra (Surface c) (End T') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') T'
    Module.Finite (Surface c) (End T') := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Base K) (End T') := nativeActualGlobalEndBaseAlgebra (originalArcGammaDisk c π') T'
  letI : Algebra W₀ (End T) := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π) T
  letI : Module.Finite W₀ (End T) := finite
  letI : Algebra (Surface c) (End T') := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom π') T'
  refine nativeActualEndTensor_finite_of_originalWire F (wireToAffineArc c i hi) (affineArcFromDisk c) ?_ ?_
  · intro w
    change F ((1 : Base K) ⊗ₜ[B₀] nativeActualGlobalEnd_scalarRingHom T (nativeActualContractionGammaHom π w)) =
      nativeActualGlobalEnd_scalarRingHom T' (nativeActualContractionGammaHom π' (wireToAffineArc c i hi w))
    exact (oldReads (nativeActualContractionGammaHom π w)).trans
      (congrArg (nativeActualGlobalEnd_scalarRingHom T')
        (nativeActualContractionGammaHom_natural π π' g (CommRingCat.ofHom (wireToAffineArc c i hi)) square w))
  · intro a
    rfl

#print axioms nativeActualOriginalArcEnd_finite
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcEndScalar
end
