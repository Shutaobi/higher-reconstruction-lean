import HigherReconstruction.PaperJoins.Sec081OriginalExceptionalPoneIsClosedInActualCentralSurface
import D5ActualOriginalArcEndManuscriptCenter
import HigherReconstruction.D5GeoCompletedChartSquare
import HigherReconstruction.PaperJoins.Sec081OriginalClosedFibreCharactersFromActualSameCentralTensor

/-! The Cartan-origin scalar assumption in the tensor descent is
not an extra geometric assumption. It follows from the same original
signed wire action and the literal time/closed-point residue. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMArcManuscriptCoordinates
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalPublishedCentralCut HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
open ChartLift
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 210000
variable {K : Type u} [Field K] [CharZero K] (c i : K) (hi : i^2 = -1)
attribute [local instance] centralAlg

def nativeActualCartanAtOriginAlgebra81 (K : Type u) [Field K] : Algebra (Cartan K) K :=
  (MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5→K)).toAlgebra

omit [CharZero K] in
theorem nativeActualCartanAtOrigin_reads81 (j : Fin 5) :
    letI := nativeActualCartanAtOriginAlgebra81 K
    algebraMap (Cartan K) K (MvPolynomial.X j)=0 := by
  change MvPolynomial.eval₂Hom (RingHom.id K) (0 : Fin 5→K) (MvPolynomial.X j)=0
  rw [MvPolynomial.eval₂Hom_X']
  rfl

def nativeActualCentralSameKappaResidueAlg81 : centralRing K→ₐ[K]K :=
  { originalCentralResidueForSameKappa81 c with
    commutes' := fun k => by
      rw [←(overRing c).commutes k]
      change originalCentralResidueForSameKappa81 c ((timeMap c).q
        (Ideal.Quotient.mk _ (MvPowerSeries.C k)))=k
      rw [originalCentralResidueForSameKappa_reads_all81,residue_mk,MvPowerSeries.constantCoeff_C] }

theorem nativeActualCentralSameKappaResidue_constants81 (k : K) :
    nativeActualCentralSameKappaResidueAlg81 c (ChartLift.constants K k)=k := by
  change originalCentralResidueForSameKappa81 c ((timeMap c).q
      (Ideal.Quotient.mk _ (MvPowerSeries.C k)))=k
  rw [originalCentralResidueForSameKappa_reads_all81,residue_mk,MvPowerSeries.constantCoeff_C]

theorem nativeActualCentralCartanCoefficientResidue81 (b : Cartan K) :
    letI := nativeActualCartanAtOriginAlgebra81 K
    nativeActualCentralSameKappaResidueAlg81 c (algebraMap (Ambient K) (centralRing K) (MvPolynomial.C b)) =
      algebraMap (Cartan K) K b := by
  change nativeActualCentralSameKappaResidueAlg81 c (ChartLift.central K (MvPolynomial.C b))=_
  rw [ChartLift.central,MvPolynomial.eval₂Hom_C,RingHom.comp_apply]
  exact nativeActualCentralSameKappaResidue_constants81 c _

variable (V : (publishedCompletedCentralSurface K c i hi).Modules)
def nativeActualCentralGlobalEndKAlgebra81 : Algebra K (CategoryTheory.End V) :=
  letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) V
  Algebra.compHom (CategoryTheory.End V) (algebraMap K (centralRing K))

variable [IsLocalRing (centralRing K)]
theorem nativeActualSameOldCartanOriginReadOnSameCentralTensor81
    (U : (independentOldRawScheme K).Modules)
    (e :
      letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
      letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) V
      centralRing K⊗[Ambient K]CategoryTheory.End U ≃ₐ[centralRing K]CategoryTheory.End V)
    (b : Cartan K) :
    letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
    letI := nativeActualGlobalEndBaseAlgebra ((nativeActualContractionGammaHom (independentOldRawWireProjection K)).comp (originalBToSurface K)) U
    letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) V
    letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V
    letI := nativeActualCartanAtOriginAlgebra81 K
    Ideal.Quotient.mk (originalAlgebraClosedScalarIdeal81 (centralRing K) (CategoryTheory.End V))
       (e ((1:centralRing K)⊗ₜ[Ambient K](algebraMap (Cartan K) (CategoryTheory.End U) b))) =
      algebraMap K (NativeSameCompletedClosedFibre81 (centralRing K) (CategoryTheory.End V))
        (algebraMap (Cartan K) K b) := by
  letI := originalWireEndManuscriptAmbientAlgebra i (independentOldRawWireProjection K) U
  letI := nativeActualGlobalEndBaseAlgebra ((nativeActualContractionGammaHom (independentOldRawWireProjection K)).comp (originalBToSurface K)) U
  letI := nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (publishedCompletedCentralSurface_toCentral K c i hi)) V
  letI := nativeActualCentralGlobalEndKAlgebra81 c i hi V
  letI := nativeActualCartanAtOriginAlgebra81 K
  letI : IsScalarTower K (centralRing K) (CategoryTheory.End V) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower (Cartan K) (Ambient K) (CategoryTheory.End U) :=
    originalWireEndManuscriptAmbientTower i (independentOldRawWireProjection K) U
  let ι : CategoryTheory.End U →ₐ[Ambient K]centralRing K⊗[Ambient K]CategoryTheory.End U :=
    Algebra.TensorProduct.includeRight
  change Ideal.Quotient.mk _ (e (ι (algebraMap (Cartan K) (CategoryTheory.End U) b)))=_
  rw [IsScalarTower.algebraMap_apply (Cartan K) (Ambient K) (CategoryTheory.End U),ι.commutes,
    IsScalarTower.algebraMap_apply (Ambient K) (centralRing K) (centralRing K⊗[Ambient K]CategoryTheory.End U),e.commutes]
  rw [nativeSameCompletedClosedScalarsRead81 (nativeActualCentralSameKappaResidueAlg81 c)]
  exact congrArg (algebraMap K (NativeSameCompletedClosedFibre81 (centralRing K) (CategoryTheory.End V)))
    (nativeActualCentralCartanCoefficientResidue81 c b)

#print axioms nativeActualCentralSameKappaResidueAlg81
#print axioms nativeActualSameOldCartanOriginReadOnSameCentralTensor81
end HigherReconstruction.D5ActualAffine
end
