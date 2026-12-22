import D5ActualOriginalWireFromManuscriptAmbient
import D5ActualOriginalArcEndScalar
import D5ActualRelativeTensorCenterWireRead

/-! The actual wire's action on the chosen T gives the V76 manuscript
ambient action, with the same Cartan algebra. The actual Surface(c)
center of the first tensor sends the manuscript generators to the
unchanged old action on that tensor, not to independently chosen lifts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open GenericDoubleRoot Weyl Singular ChartLift
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMArcGammaTarget HROriginalKMArcEndScalar
open HROriginalKMArcTargetTensorIso
open KMOverlap.UniversalSixth.HROriginalKMOriginalCartanBase
open scoped TensorProduct
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
local notation "W₀" => KMOverlap.UniversalSixth.HROriginalWireBase.Surface K
local notation "B₀" => OriginalParameters K

def originalWireEndManuscriptAmbientAlgebra (i : K)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (T : X.Modules) : Algebra (Ambient K) (End T) :=
  nativeActualGlobalEndBaseAlgebra
    ((nativeActualContractionGammaHom π).comp (originalWireFromManuscriptAmbient i)) T

theorem originalWireEndManuscriptAmbientTower (i : K)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (T : X.Modules) :
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
    IsScalarTower B₀ (Ambient K) (End T) := by
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Ambient K) (End T) := originalWireEndManuscriptAmbientAlgebra i π T
  apply IsScalarTower.of_algebraMap_eq
  intro b
  change nativeActualGlobalEnd_scalarRingHom T (nativeActualContractionGammaHom π (originalBToSurface K b)) =
    nativeActualGlobalEnd_scalarRingHom T
      (nativeActualContractionGammaHom π (originalWireFromManuscriptAmbient i (MvPolynomial.C b)))
  rw [originalWireFromManuscriptAmbient_coeff]

theorem actualOriginalArcTensorEndCenter_reads_manuscript
    (c i : K) (hi : i ^ 2 = -1)
    (π : X ⟶ Spec (CommRingCat.of W₀)) (T : X.Modules)
    (a : Ambient K) :
    letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
    letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
    actualOriginalArcTensorEndCenter c i hi π T (ChartLift.arc c a) =
      (1 : Base K) ⊗ₜ[B₀] (originalWireEndScalar π T (originalWireFromManuscriptAmbient i a)) := by
  letI : Algebra B₀ (Base K) := originalWireArcDiskAlgebra c
  letI : Algebra B₀ W₀ := (originalBToSurface K).toAlgebra
  letI : Algebra B₀ (End T) := nativeActualGlobalEndBaseAlgebra (originalWireGammaCartan π) T
  letI : Algebra (Base K) (Surface c) := (affineArcFromDisk c).toAlgebra
  let target := originalArcTargetEquiv_overDisk c i hi
  let w := originalWireFromManuscriptAmbient i a
  have ha : wireToAffineArc c i hi w = ChartLift.arc c a :=
    DFunLike.congr_fun (originalWireFromManuscriptAmbient_reads_arc c i hi) a
  have hb : target ((1 : Base K) ⊗ₜ[B₀] w) = wireToAffineArc c i hi w :=
    originalArcTargetTensorEquiv_from_wire c i hi w
  rw [← ha, ← hb]
  exact nativeActualRelativeTensorCenter_reads_old target (originalWireEndScalar π T) w

#print axioms originalWireEndManuscriptAmbientAlgebra
#print axioms originalWireEndManuscriptAmbientTower
#print axioms actualOriginalArcTensorEndCenter_reads_manuscript
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
end
