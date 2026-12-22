import D5ActualOriginalTraceCornerBoddingtonClosedWords
import D5GeoActualCBHTraceCoefficientTransport

/-! Explicit trace-zero integral candidate lifts of the printed scalar
coordinate functions. For a=none, b=0, spine 1,2, and c=3,d=4,
these are Boddington's three path combinations with the finite polynomial
corrections at trace zero. This file constructs elements, not their
relation or a map from the printed surface. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

private abbrev b (j : Fin 5) : ActualCBHAffineTraceBase K := originalCBHTraceCartanRead K j
private abbrev s1 : ActualCBHAffineTraceBase K :=
  b K 0 + b K 1 + b K 2 + b K 3
private abbrev s2 : ActualCBHAffineTraceBase K :=
  b K 0 * b K 1 + b K 0 * b K 2 + b K 0 * b K 3 +
  b K 1 * b K 2 + b K 1 * b K 3 + b K 2 * b K 3
private abbrev s3 : ActualCBHAffineTraceBase K :=
  b K 0 * b K 1 * b K 2 + b K 0 * b K 1 * b K 3 +
  b K 0 * b K 2 * b K 3 + b K 1 * b K 2 * b K 3

private abbrev C : ActualCBHAffineTraceBase K →+* TraceExtendingCorner K :=
  algebraMap _ _

def traceBoddingtonNormU : TraceExtendingCorner K :=
  traceBoddingtonAba K + C K (b K 0 ^ 2)

def traceBoddingtonNormV : TraceExtendingCorner K :=
  traceBoddingtonAcdA K - C K (b K 4) * (traceBoddingtonNormU K + C K (s2 K))

def traceBoddingtonNormW : TraceExtendingCorner K :=
  traceBoddingtonAcdBa K - C K (b K 0) * traceBoddingtonAcdA K +
    C K (b K 4) * (C K (s1 K) * traceBoddingtonNormU K + C K (s3 K))

#print axioms traceBoddingtonNormU
#print axioms traceBoddingtonNormV
#print axioms traceBoddingtonNormW
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
