import D5ActualAffineCBHTraceOrdinaryPathRead

/-! The actual zero specialization respects the extending idempotent
and hence restricts to a homomorphism of genuine corner rings. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

def traceOrdinaryE0 : TraceOrdinaryPi K := e (fun _ : Option V => (0 : K)) none

instance traceOrdinaryE0_idem : Fact (traceOrdinaryE0 K * traceOrdinaryE0 K = traceOrdinaryE0 K) :=
  ⟨e_none_idempotent (fun _ : Option V => (0 : K))⟩

abbrev TraceOrdinaryExtendingCorner := IdempotentCorner.Carrier (traceOrdinaryE0 K)

local instance traceOrdinaryCorner_origin_alg :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

def traceOrdinaryCornerRead : TraceExtendingCorner K →+* TraceOrdinaryExtendingCorner K where
  toFun a := ⟨traceOrdinaryPathRead K a.val, ⟨by
    simpa only [map_mul, traceOrdinaryPathRead_extending] using
      congrArg (traceOrdinaryPathRead K) a.property.1, by
    simpa only [map_mul, traceOrdinaryPathRead_extending] using
      congrArg (traceOrdinaryPathRead K) a.property.2⟩⟩
  map_zero' := Subtype.ext (traceOrdinaryPathRead K).toRingHom.map_zero
  map_one' := Subtype.ext (traceOrdinaryPathRead_extending K)
  map_add' a b := Subtype.ext ((traceOrdinaryPathRead K).toRingHom.map_add a.val b.val)
  map_mul' a b := Subtype.ext ((traceOrdinaryPathRead K).toRingHom.map_mul a.val b.val)

theorem traceOrdinaryCornerRead_val (a : TraceExtendingCorner K) :
    (traceOrdinaryCornerRead K a).val = traceOrdinaryPathRead K a.val :=
  rfl

theorem traceOrdinaryCornerRead_scalar (a : ActualCBHAffineTraceBase K) :
    traceOrdinaryCornerRead K (algebraMap (ActualCBHAffineTraceBase K) (TraceExtendingCorner K) a) =
      algebraMap K (TraceOrdinaryExtendingCorner K) (traceOrdinaryOrigin K a) := by
  apply Subtype.ext
  calc
    _ = algebraMap (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) a * traceOrdinaryE0 K := by
      rw [traceOrdinaryCornerRead_val, traceExtendingCorner_algebraMap_val, map_mul,
        (traceOrdinaryPathRead K).commutes, traceOrdinaryPathRead_extending]
      rfl
    _ = _ := (IdempotentCorner.algebraMap_val (traceOrdinaryE0 K) K
      (traceOrdinaryOrigin K a)).symm

#print axioms traceOrdinaryCornerRead_val
#print axioms traceOrdinaryCornerRead_scalar
end AffinePresentation
