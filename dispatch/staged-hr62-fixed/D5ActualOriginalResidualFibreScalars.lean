import D5ActualFibreTensorPolynomialSurj
import D5ActualOriginalResidualFibreWireZ
import HROriginalKMSixArcPairPrincipal

/-! The actual R_c-fibre can be computed over the precompletion
Surface by the native Cartesian completion square. Use its literal
composition Surface→R_c→F, not an arbitrary target scalar model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5ActualAffine
open W4Universal UniversalResidual GenericDoubleRoot Weyl Singular
open HROriginalResidualOffWireReads HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings HROriginalKMOriginalWireArcEquation
open scoped TensorProduct
universe u
variable {K F : Type u} [Field K] [CharZero K] [Field F]
variable (c i : K) (hi : i ^ 2 = -1) (r : Fin 5) (λ : Local.BaseRing c →+* F)

abbrev ActualOriginalResidualFibreRing : Type u :=
  letI : Algebra (Surface c) F := (λ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
    chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  F ⊗[Surface c] firstArcTensor c (originalPivotSurfaceScalar K r)

instance originalResidualFibreCommRing : CommRing (ActualOriginalResidualFibreRing c i hi r λ) := by
  letI : Algebra (Surface c) F := (λ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
    chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  exact inferInstanceAs (CommRing (F ⊗[Surface c] firstArcTensor c (originalPivotSurfaceScalar K r)))

def originalResidualFibreScalar : F →+* ActualOriginalResidualFibreRing c i hi r λ := by
  letI : Algebra (Surface c) F := (λ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
    chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  exact (actualFibreTensorLeft (S := Surface c) (F := F)
    (A := firstArcTensor c (originalPivotSurfaceScalar K r))).toRingHom

def originalResidualFibreFromArc :
    firstArcTensor c (originalPivotSurfaceScalar K r) →+* ActualOriginalResidualFibreRing c i hi r λ := by
  letI : Algebra (Surface c) F := (λ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) (firstArcTensor c (originalPivotSurfaceScalar K r)) :=
    chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  exact (actualFibreTensorRight (S := Surface c) (F := F)
    (A := firstArcTensor c (originalPivotSurfaceScalar K r))).toRingHom

def originalResidualFibreFromOld : EAt K r →+* ActualOriginalResidualFibreRing c i hi r λ :=
  (originalResidualFibreFromArc c i hi r λ).comp (chartToFirstArcTensor c (originalPivotSurfaceScalar K r))

theorem originalResidualFibreFromArc_reads_surface (z : Surface c) :
    originalResidualFibreFromArc c i hi r λ (affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi z) =
      originalResidualFibreScalar c i hi r λ (λ (morphism c z)) := by
  let A := firstArcTensor c (originalPivotSurfaceScalar K r)
  letI : Algebra (Surface c) F := (λ.comp (morphism c)).toAlgebra
  letI : Algebra (Surface c) A := chartAffineContractionAlgebra c (originalPivotSurfaceScalar K r) i hi
  let L : F →ₐ[Surface c] F ⊗[Surface c] A := actualFibreTensorLeft
  let R : A →ₐ[Surface c] F ⊗[Surface c] A := actualFibreTensorRight
  change R (algebraMap (Surface c) A z) = L (algebraMap (Surface c) F z)
  exact (R.commutes z).trans (L.commutes z).symm

theorem originalResidualFibreFromOld_reads_wire (z : HROriginalWireBase.Surface K) :
    originalResidualFibreFromOld c i hi r λ (originalPivotSurfaceScalar K r z) =
      originalResidualFibreScalar c i hi r λ (λ (morphism c (wireToAffineArc c i hi z))) := by
  have h : (affineTargetToFirstArc c (originalPivotSurfaceScalar K r) i hi) (wireToAffineArc c i hi z) =
      chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (originalPivotSurfaceScalar K r z) :=
    DFunLike.congr_fun (affineTargetToFirstArc_reads_wire c (originalPivotSurfaceScalar K r) i hi) z
  change originalResidualFibreFromArc c i hi r λ
    (chartToFirstArcTensor c (originalPivotSurfaceScalar K r) (originalPivotSurfaceScalar K r z)) = _
  rw [← h]
  exact originalResidualFibreFromArc_reads_surface c i hi r λ (wireToAffineArc c i hi z)

#print axioms originalResidualFibreFromArc_reads_surface
#print axioms originalResidualFibreFromOld_reads_wire
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
