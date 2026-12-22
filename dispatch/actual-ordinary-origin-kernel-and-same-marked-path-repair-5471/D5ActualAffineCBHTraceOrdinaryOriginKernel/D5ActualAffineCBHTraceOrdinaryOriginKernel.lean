import D5ActualAffineCBHTraceOrdinaryOrigin
import D5ActualAffineCBHMappedPolynomialOriginSpan

/-! The ordinary trace origin kills exactly the ideal of all six
literal marked moment parameters, not just a smaller chosen line. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u
variable (K : Type u) [Field K] [CharZero K]

theorem traceOrdinaryOrigin_ker :
    RingHom.ker (traceOrdinaryOrigin K).toRingHom = Ideal.span (Set.range (traceParam K)) := by
  let f : ActualCBHAffineParameterPolynomial K →ₐ[K] ActualCBHAffineTraceBase K :=
    Ideal.Quotient.mkₐ K (actualCBHAffineTraceIdeal K)
  let g : ActualCBHAffineParameterPolynomial K →ₐ[K] K :=
    MvPolynomial.aeval (fun _ : Option V => (0 : K))
  have hfg : (traceOrdinaryOrigin K).comp f = g := by
    apply MvPolynomial.algHom_ext
    intro v
    calc
      _ = traceOrdinaryOrigin K (traceParam K v) := rfl
      _ = 0 := traceOrdinaryOrigin_param K v
      _ = _ := (MvPolynomial.aeval_X (fun _ : Option V => (0 : K)) v).symm
  apply le_antisymm
  · intro a ha
    have hs : Function.Surjective f :=
      (Ideal.Quotient.mk_surjective : Function.Surjective (Ideal.Quotient.mk (actualCBHAffineTraceIdeal K)))
    obtain ⟨p, rfl⟩ := hs a
    have hg : g p = 0 :=
      (AlgHom.congr_fun hfg p).symm.trans (RingHom.mem_ker.mp ha)
    have hm := mappedPolynomial_sub_origin_mem_span f p
    change f p - algebraMap K (ActualCBHAffineTraceBase K) (g p) ∈
      Ideal.span (Set.range (traceParam K)) at hm
    simpa only [hg, map_zero, sub_zero] using hm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact RingHom.mem_ker.mpr (traceOrdinaryOrigin_param K v)

#print axioms traceOrdinaryOrigin_ker
end AffinePresentation
