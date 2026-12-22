import D5ActualExtendedOrdinaryDeleteUniversal
import D5ActualAffineCBHTraceMarkedUniversal

/-! The actual trace-zero Cartan and actual disk parameter
specializations of the ordinary finite path presentation. This is
the literal quotient of the previously constructed affine path data
by the original extending marked vertex, before any completion. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K] [CharZero K]

def traceOrdinaryDeletedFinite :
    Diagram (originalCBHTraceCartanRead K) (traceMarked K).OrdinaryDeleted :=
  (traceMarked K).ordinaryDeletedDiagram

theorem traceOrdinaryDeleted_presented :
    Presented (traceOrdinaryDeletedFinite K) :=
  (traceMarked K).ordinaryDeleted_presented (traceMarked_universal K)

theorem traceOrdinaryDelete_extending :
    (traceMarked K).ordinaryDeleteMap (traceE0 K) = 0 :=
  (congrArg (traceMarked K).ordinaryDeleteMap (traceMarked_extending K).symm).trans
    ((traceMarked K).ordinaryDeleteMap_free)

def diskArcOrdinaryDeletedFinite (c : K) :
    Diagram (Weyl.diskArc c) (cartanMarked (Weyl.diskArc c)).OrdinaryDeleted :=
  (cartanMarked (Weyl.diskArc c)).ordinaryDeletedDiagram

theorem diskArcOrdinaryDeleted_presented (c : K) :
    Presented (diskArcOrdinaryDeletedFinite K c) :=
  (cartanMarked (Weyl.diskArc c)).ordinaryDeleted_presented (cartanMarked_isUniversal (Weyl.diskArc c))

#print axioms traceOrdinaryDeleted_presented
#print axioms traceOrdinaryDelete_extending
#print axioms diskArcOrdinaryDeleted_presented
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
end
