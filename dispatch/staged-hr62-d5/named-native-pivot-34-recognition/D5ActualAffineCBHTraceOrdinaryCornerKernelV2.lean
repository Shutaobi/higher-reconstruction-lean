import D5ActualAffineCBHTraceOrdinaryPathKernel
import D5ActualAffineCBHTraceOrdinaryCornerRead

/-! Non-flat comparison of the actual ordinary corner kernel with the
extension of the literal six marked moment parameters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance (priority := 2000) cornerKernelOrdinaryOrigin :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

def traceOrdinaryCornerOriginIdeal : Ideal (TraceExtendingCorner K) :=
  (RingHom.ker (traceOrdinaryOrigin K).toRingHom).map
    (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K))

instance traceOrdinaryCornerOriginIdeal_twoSided : (traceOrdinaryCornerOriginIdeal K).IsTwoSided :=
  mappedScalarIdeal_isTwoSided (A := TraceExtendingCorner K)
    (RingHom.ker (traceOrdinaryOrigin K).toRingHom)

theorem traceOrdinaryCornerRead_ker :
    RingHom.ker (traceOrdinaryCornerRead K) = traceOrdinaryCornerOriginIdeal K := by
  apply Ideal.ext
  intro x
  calc
    _ ↔ traceOrdinaryCornerRead K x = 0 := RingHom.mem_ker
    _ ↔ traceOrdinaryPathRead K x.val = 0 := by
      constructor
      · intro h
        exact congrArg (fun y : TraceOrdinaryExtendingCorner K => y.val) h
      · intro h
        exact Subtype.ext h
    _ ↔ x.val ∈ traceOrdinaryPathOriginIdeal K :=
      (RingHom.mem_ker (f := (traceOrdinaryPathRead K).toRingHom)).symm.trans
        (by rw [traceOrdinaryPathRead_ker K])
    _ ↔ _ := (corner_mem_mappedScalarIdeal_iff
      (traceE0 K) (RingHom.ker (traceOrdinaryOrigin K).toRingHom) x).symm

theorem traceOrdinaryCornerRead_ker_marked :
    RingHom.ker (traceOrdinaryCornerRead K) =
      (Ideal.span (Set.range (traceParam K))).map
        (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K)) := by
  rw [traceOrdinaryCornerRead_ker, traceOrdinaryCornerOriginIdeal, traceOrdinaryOrigin_ker]

#print axioms traceOrdinaryCornerOriginIdeal_twoSided
#print axioms traceOrdinaryCornerRead_ker
#print axioms traceOrdinaryCornerRead_ker_marked
end AffinePresentation
