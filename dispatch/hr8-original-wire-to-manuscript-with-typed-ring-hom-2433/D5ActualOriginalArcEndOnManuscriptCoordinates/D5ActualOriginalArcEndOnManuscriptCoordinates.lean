import D5ActualOriginalArcEndManuscriptCenter
import D5ActualOriginalArcEndSurfaceUpgrade
import HigherReconstruction.D5GeoCompletedChartSquare

/-! The literal first tensor End algebra satisfies the manuscript
OnCoordinates entry on the same T. Thus V76's completedCut and pointed
reduction may use the actual Surface(c) action, with no ad hoc scalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget HROriginalKMArcEndScalar
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] [CharZero K] {X Y : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

theorem actualOriginalArcEnd_onManuscriptCoordinates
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
          nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r)) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
    letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
      actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
    OnCoordinates c (End T) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
  letI : Algebra (Surface c) (Base K ⊗[B₀] End T) :=
    actualOriginalArcTensorEndSurfaceAlgebra c i hi π π' g square T T' F oldReads
  intro j x
  rw [← ChartLift.arc_X c j, Algebra.smul_def, Algebra.smul_def]
  change actualOriginalArcTensorEndCenter c i hi π T (ChartLift.arc c (MvPolynomial.X j)) *
      ((1 : Base K) ⊗ₜ[B₀] x) =
    (1 : Base K) ⊗ₜ[B₀] (originalWireEndScalar π T
      (originalWireFromManuscriptAmbient i (MvPolynomial.X j)) * x)
  rw [actualOriginalArcTensorEndCenter_reads_manuscript, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

#print axioms actualOriginalArcEnd_onManuscriptCoordinates
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
