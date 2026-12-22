import D5ActualAffineCBHTraceOrdinaryPathIdealQuotient
import D5ActualAffineCBHTraceOrdinaryPathUniversal

/-! The kernel of the actual zero-moment path read, not the kernel of
a separate chosen presentation of the ordinary fibre. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

local instance (priority := 2000) pathKernelOrdinaryOrigin :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPi K) :=
  traceOriginAlgebra K (TraceOrdinaryPi K)

local instance (priority := 2000) pathKernelQuotientOrigin :
    Algebra (ActualCBHAffineTraceBase K) (TraceOrdinaryPathIdealQuotient K) :=
  traceOriginAlgebra K (TraceOrdinaryPathIdealQuotient K)

theorem traceOrdinaryPathRead_ker :
    RingHom.ker (traceOrdinaryPathRead K).toRingHom = traceOrdinaryPathOriginIdeal K := by
  apply le_antisymm
  · intro x hx
    have hx0 : traceOrdinaryPathRead K x = 0 := RingHom.mem_ker.mp hx
    obtain ⟨f, hf, -⟩ := traceOrdinaryPathUniversal K (traceOrdinaryPathIdealMkAlg K)
    have h : f (traceOrdinaryPathRead K x) = traceOrdinaryPathIdealMkAlg K x :=
      AlgHom.congr_fun hf x
    rw [hx0, map_zero, traceOrdinaryPathIdealMkAlg_apply] at h
    exact Ideal.Quotient.eq_zero_iff_mem.mp h.symm
  · unfold traceOrdinaryPathOriginIdeal
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r ∈
      RingHom.ker (traceOrdinaryPathRead K).toRingHom
    apply RingHom.mem_ker.mpr
    change traceOrdinaryPathRead K (algebraMap (ActualCBHAffineTraceBase K) (TracePi K) r) = 0
    rw [(traceOrdinaryPathRead K).commutes]
    change algebraMap K (TraceOrdinaryPi K) (traceOrdinaryOrigin K r) = 0
    have hr0 : traceOrdinaryOrigin K r = 0 := RingHom.mem_ker.mp hr
    rw [hr0, map_zero]

#print axioms traceOrdinaryPathRead_ker
end AffinePresentation
