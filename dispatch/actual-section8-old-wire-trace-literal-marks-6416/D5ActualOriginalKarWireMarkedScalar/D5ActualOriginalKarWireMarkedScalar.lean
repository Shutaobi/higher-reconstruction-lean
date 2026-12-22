import D5ActualOriginalKarMarkedChoice
import D5ActualAffineCBHIdempotentCornerScalar
import D5ActualGlobalMarkedCornerScalarProduct

/-! The full original Wire ring acts on the true extending corner of
the originally chosen old bundle. Its corner value reads the same
geometric O-split, with the actual contraction, not a new mark. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMOriginalCartanBase
open Moment.Transfer.Extending.AffinePresentation

universe u
variable {K : Type u} [Field K] [CharZero K]
variable {U : (independentOldRawScheme K).Modules} (D : NativeActualOriginalKarMarkedChoice U)

abbrev actualWireE0 : End U :=
  letI := nativeActualOldCartanEndAlgebra U
  D.actualOrdinaryDiagram.E none

instance actualWireE0_idempotent : Fact (D.actualWireE0 * D.actualWireE0 = D.actualWireE0) := by
  letI := nativeActualOldCartanEndAlgebra U
  refine ⟨?_⟩
  simpa only [if_pos rfl] using D.actualOrdinaryDiagram.ortho none none

theorem actualWireE0_reads : D.projection ≫ D.unit = D.actualWireE0 := by
  letI := nativeActualOldCartanEndAlgebra U
  exact (D.actualOrdinaryDiagram_reads_free).symm

def actualWireEndAlgebra : Algebra (HROriginalWireBase.Surface K) (End U) :=
  nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom (independentOldRawWireProjection K)) U

def actualWireCornerScalar : HROriginalWireBase.Surface K →+* IdempotentCorner.Carrier D.actualWireE0 := by
  letI := actualWireEndAlgebra (U := U)
  exact IdempotentCorner.scalar D.actualWireE0 (HROriginalWireBase.Surface K)

theorem actualWireCornerScalar_val (w : HROriginalWireBase.Surface K) :
    (D.actualWireCornerScalar w).val =
      nativeActualGlobalEnd_scalarRingHom U (nativeActualContractionGammaHom (independentOldRawWireProjection K) w) *
        D.actualWireE0 := by
  letI := actualWireEndAlgebra (U := U)
  exact IdempotentCorner.scalar_val D.actualWireE0 (HROriginalWireBase.Surface K) w

theorem actualWireCornerScalar_O_read (w : HROriginalWireBase.Surface K) :
    (D.actualWireCornerScalar w).val =
      (originalCechGlobalScalarCorner D.unit D.projection D.isSplit D.actualWireE0 D.actualWireE0_reads
        (nativeActualContractionGammaHom (independentOldRawWireProjection K) w)).val :=
  (D.actualWireCornerScalar_val w).trans
    (originalCechGlobalScalarCorner_global_read D.unit D.projection D.isSplit D.actualWireE0
      D.actualWireE0_reads (nativeActualContractionGammaHom (independentOldRawWireProjection K) w)).symm

theorem actualWireCornerScalar_Cartan_val (b : OriginalParameters K) :
    letI := nativeActualOldCartanEndAlgebra U
    (D.actualWireCornerScalar (originalBToSurface K b)).val =
      algebraMap (OriginalParameters K) (End U) b * D.actualWireE0 :=
  D.actualWireCornerScalar_val (originalBToSurface K b)

#print axioms actualWireE0_reads
#print axioms actualWireCornerScalar_O_read
#print axioms actualWireCornerScalar_Cartan_val
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
