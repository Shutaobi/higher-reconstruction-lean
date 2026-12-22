import HROriginalKMOriginalCompletedChartPushoutOverWire
import D5ActualOriginalKMFullAffineMomentBaseAlgEquiv
import D5ActualOriginalKMExtendedMoment

/-! All signed affine D5 moment parameters on the actual completed
contraction target. Composition uses the original wire/Cartan face,
the literal first arc square, and the very map to Local.BaseRing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open CategoryTheory
open GenericDoubleRoot Weyl Singular
open HROriginalKMOriginalCartanBase
open HROriginalKMOriginalWireArcEquation HROriginalKMOriginalWireArcScalarSquare
open HROriginalKMOriginalWireArcRingPushout Moment.Transfer.GeometryMap.Reduction
open HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalCompletedCartan_reads_exact_disk (b : OriginalParameters K) :
    wireToActualCompletedTarget c i hi (originalBToSurface K b) =
      morphism c (affineArcFromDisk c (parameter c b)) := by
  have h : wireToAffineArc c i hi (originalBToSurface K b) =
      affineArcFromDisk c (parameter c b) :=
    congrArg (fun f : CommRingCat.of (OriginalParameters K) ⟶
      CommRingCat.of (Affine.Surface c) => f.hom b) (wireArcRing_square c i hi)
  exact congrArg (morphism c) h

def originalCompletedAffineMomentScalar : ActualCBHAffineTraceBase K →+* Local.BaseRing c :=
  (wireToActualCompletedTarget c i hi).comp
    ((originalBToSurface K).comp (originalKMFullAffineMomentBaseEquiv K).toRingHom)

theorem originalCompletedAffineMomentScalar_reads (v : Option (Fin 5)) :
    originalCompletedAffineMomentScalar K c i hi (actualCBHTraceClass K (MvPolynomial.X v)) =
      morphism c (affineArcFromDisk c (actualD5AffineMoment (diskArc c) v)) := by
  change wireToActualCompletedTarget c i hi
      (originalBToSurface K (originalKMFullAffineMomentBaseEquiv K
        (actualCBHTraceClass K (MvPolynomial.X v)))) = _
  rw [originalKMFullAffineMomentBaseEquiv_reads,
    originalCompletedCartan_reads_exact_disk, originalKMExtendedMoment_reads_disk]

theorem originalCompletedAffineMomentScalar_reads_wholeCentral (v : Option (Fin 5)) :
    (timeMap c).q (originalCompletedAffineMomentScalar K c i hi
      (actualCBHTraceClass K (MvPolynomial.X v))) = 0 := by
  change originalWireToWholeCentral c i hi
      (originalBToSurface K (originalKMFullAffineMomentBaseEquiv K
        (actualCBHTraceClass K (MvPolynomial.X v)))) = 0
  rw [originalKMFullAffineMomentBaseEquiv_reads]
  exact originalKMExtendedMoment_reads_wholeCentral c i hi v

#print axioms originalCompletedCartan_reads_exact_disk
#print axioms originalCompletedAffineMomentScalar_reads_wholeCentral
#print axioms originalCompletedAffineMomentScalar_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
