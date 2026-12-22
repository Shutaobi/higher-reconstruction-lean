import D5ActualOriginalKarWireMarkedScalar
import D5GeoActualCBHTraceWireSurface
import D5ActualAffineCBHTraceExtendingCorner

/-! The 5204 literal trace-coordinate surface reads the true old
Wire action on the marked O corner. All six affine parameters
match the geometric scalar action. At the extending vertex the
out-back word reads the same scalar as in the independent raw path
quotient. No claim about the whole intrinsic CBH centre is used. -/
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
variable (i : K) (hi : i ^ 2 = -1)

def actualTraceWireCornerScalar :
    OriginalCBHTraceLiteralSurface K →+* IdempotentCorner.Carrier D.actualWireE0 :=
  D.actualWireCornerScalar.comp (originalCBHTraceLiteralSurfaceToWire K i hi).toRingHom

theorem actualTraceWireCornerScalar_parameter_val (a : ActualCBHAffineTraceBase K) :
    letI := nativeActualOldCartanEndAlgebra U
    (D.actualTraceWireCornerScalar i hi (originalCBHTraceLiteralSurfaceScalar K a)).val =
      algebraMap (OriginalParameters K) (End U) (originalCBHTraceToKMRead K a) * D.actualWireE0 := by
  letI := nativeActualOldCartanEndAlgebra U
  change (D.actualWireCornerScalar (originalCBHTraceLiteralSurfaceToWire K i hi
    (originalCBHTraceLiteralSurfaceScalar K a))).val = _
  rw [originalCBHTraceLiteralSurfaceToWire_scalar]
  exact D.actualWireCornerScalar_Cartan_val (originalCBHTraceToKMRead K a)

theorem actualTraceWireCornerScalar_moment_val (v : Option (Fin 5)) :
    letI := nativeActualOldCartanEndAlgebra U
    (D.actualTraceWireCornerScalar i hi (originalCBHTraceLiteralSurfaceScalar K (traceParam K v))).val =
      algebraMap (OriginalParameters K) (End U) (originalKMExtendedMoment K v) * D.actualWireE0 := by
  letI := nativeActualOldCartanEndAlgebra U
  change (D.actualWireCornerScalar (originalCBHTraceLiteralSurfaceToWire K i hi
    (originalCBHTraceLiteralSurfaceScalar K (actualCBHTraceClass K (MvPolynomial.X v))))).val = _
  rw [originalCBHTraceLiteralSurfaceToWire_moment]
  exact D.actualWireCornerScalar_Cartan_val (originalKMExtendedMoment K v)

theorem actualTraceWireCornerScalar_extendingLoop_val :
    letI := nativeActualOldCartanEndAlgebra U
    (D.actualTraceWireCornerScalar i hi (originalCBHTraceLiteralSurfaceScalar K (traceParam K none))).val =
      D.actualOrdinaryDiagram.U * D.actualOrdinaryDiagram.Z := by
  letI := nativeActualOldCartanEndAlgebra U
  rw [D.actualTraceWireCornerScalar_moment_val i hi none, ← Algebra.smul_def]
  exact D.actualOrdinaryDiagram.extra.symm

#print axioms actualTraceWireCornerScalar_parameter_val
#print axioms actualTraceWireCornerScalar_moment_val
#print axioms actualTraceWireCornerScalar_extendingLoop_val
end HigherReconstruction.D5ActualAffine.NativeActualOriginalKarMarkedChoice
end
