import D5ActualAffineCBHCornerScalarIdeal
import D5ActualAffineCBHTraceOrdinaryOriginKernel
import D5ActualAffineCBHTraceOrdinaryPathRead

/-! The actual quotient by the extension of the ordinary origin ideal.
The ground scalar action is induced by the same pre-existing path scalar map. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

def traceOrdinaryPathOriginIdeal : Ideal (TracePi K) :=
  (RingHom.ker (traceOrdinaryOrigin K).toRingHom).map
    (algebraMap (ActualCBHAffineTraceBase K) (TracePi K))

instance traceOrdinaryPathOriginIdeal_twoSided : (traceOrdinaryPathOriginIdeal K).IsTwoSided :=
  mappedScalarIdeal_isTwoSided (A := TracePi K) (RingHom.ker (traceOrdinaryOrigin K).toRingHom)

abbrev TraceOrdinaryPathIdealQuotient :=
  (TracePi K) ⧸ (traceOrdinaryPathOriginIdeal K)

def traceOrdinaryPathIdealMk : TracePi K →+* TraceOrdinaryPathIdealQuotient K :=
  Ideal.Quotient.mk (traceOrdinaryPathOriginIdeal K)

instance traceOrdinaryPathIdealGroundAlgebra : Algebra K (TraceOrdinaryPathIdealQuotient K) :=
  ((traceOrdinaryPathIdealMk K).comp
    ((algebraMap (ActualCBHAffineTraceBase K) (TracePi K)).comp
      (algebraMap K (ActualCBHAffineTraceBase K)))).toAlgebra' (by
    intro a y
    have hs : Function.Surjective (traceOrdinaryPathIdealMk K) :=
      Ideal.Quotient.mk_surjective
    obtain ⟨x, rfl⟩ := hs y
    let r := algebraMap K (ActualCBHAffineTraceBase K) a
    change traceOrdinaryPathIdealMk K (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r) *
        traceOrdinaryPathIdealMk K x =
      traceOrdinaryPathIdealMk K x *
        traceOrdinaryPathIdealMk K (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r)
    rw [← map_mul, ← map_mul, Algebra.commutes r x])

local instance traceOrdinaryPathIdealTraceAlgebra :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPathIdealQuotient K) :=
  traceOriginAlgebra K (TraceOrdinaryPathIdealQuotient K)

def traceOrdinaryPathIdealMkAlg :
    TracePi K →ₐ[ActualCBHAffineTraceBase K] TraceOrdinaryPathIdealQuotient K :=
  ⟨traceOrdinaryPathIdealMk K, by
    intro r
    let s := algebraMap K (ActualCBHAffineTraceBase K) (traceOrdinaryOrigin K r)
    change Ideal.Quotient.mk (traceOrdinaryPathOriginIdeal K)
        (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r) =
      Ideal.Quotient.mk (traceOrdinaryPathOriginIdeal K)
        (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) s)
    apply Ideal.Quotient.eq.mpr
    rw [← map_sub]
    have hm : r - s ∈ RingHom.ker (traceOrdinaryOrigin K).toRingHom := by
      apply RingHom.mem_ker.mpr
      change traceOrdinaryOrigin K (r - s) = 0
      dsimp only [s]
      rw [map_sub, (traceOrdinaryOrigin K).commutes, Algebra.algebraMap_self_apply, sub_self]
    exact Ideal.mem_map_of_mem _ hm⟩

theorem traceOrdinaryPathIdealMkAlg_apply (a : TracePi K) :
    traceOrdinaryPathIdealMkAlg K a = Ideal.Quotient.mk (traceOrdinaryPathOriginIdeal K) a := rfl

#print axioms traceOrdinaryPathOriginIdeal_twoSided
#print axioms traceOrdinaryPathIdealMkAlg_apply
end AffinePresentation
