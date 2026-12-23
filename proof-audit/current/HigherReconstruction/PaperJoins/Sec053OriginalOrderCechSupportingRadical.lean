import HigherReconstruction.JXOrder
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCentreRadicalParameter
import HigherReconstruction.PaperJoins.Sec051SameOriginalUnreducedLoc

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

private theorem radicalSpanOfNilDifference53 {Z : Type u} [CommRing Z]
    (t s : Z) (nil : IsNilpotent (t-s)) :
    (Ideal.span ({t} : Set Z)).radical = (Ideal.span ({s} : Set Z)).radical := by
  have spread (I J : Ideal Z) (h : I ≤ J.radical) : I.radical ≤ J.radical := by
    rintro x ⟨n,hn⟩
    obtain ⟨m,hm⟩ := h hn
    exact ⟨n*m,by rw [pow_mul]; exact hm⟩
  have vanish (I : Ideal Z) : t-s ∈ I.radical := by
    obtain ⟨n,hn⟩ := nil
    exact ⟨n,by rw [hn]; exact I.zero_mem⟩
  have gen (v : Z) : v ∈ (Ideal.span ({v} : Set Z)).radical :=
    Ideal.le_radical (Ideal.subset_span (Set.mem_singleton _))
  apply le_antisymm
  · apply spread
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [show t = (t-s)+s from (sub_add_cancel t s).symm]
    exact Ideal.add_mem _ (vanish _) (gen s)
  · apply spread
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [show s = t-(t-s) by abel]
    exact Ideal.sub_mem _ (gen t) (vanish _)

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [AddCommGroup M] [Module R M]
    (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
/-- The actual support used by Order.stacksAt, not a new choice of parameter.
Two lifts of the same reduced X need not be equal in the original algebra:
their difference here is nilpotent, as a scalar in the original centre. -/
theorem originalOrderCechSupportingRadical53 :
    (Ideal.span ({algebraMap R (Subalgebra.center R (Stable R M)) A.supporting.t} :
      Set (Subalgebra.center R (Stable R M)))).radical =
        (⊥ : Ideal (Subalgebra.center R (Stable R M))).jacobson := by
  let S₀ := Stable R M
  let Z := Subalgebra.center R S₀
  let θ : S₀ ≃ₐ[k] S₀ := AlgEquiv.refl
  let Q := A.pack.chart
  let c := chooseParameter A.res (Standard.stableDim k A.locus.generator)
  have h₁ : Q.q (algebraMap R S₀ A.supporting.t) = Parameter.parameter k A.pack.R :=
    A.supporting.marked
  have h₀ : Q.q (algebraMap R S₀ c.t) = Parameter.parameter k A.pack.R :=
    chosen_X A.res (Standard.stableDim k A.locus.generator)
  let z := algebraMap R Z A.supporting.t
  let w := algebraMap R Z c.t
  have nil : IsNilpotent (z-w) := by
    letI := _root_.HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.reducedScalars θ Q
    let I := LinearMap.ker (ordinaryMap θ Q)
    letI : Module.Finite k I := ordinaryKernel_finite θ Q
    let d := A.supporting.t - c.t
    have hd : d ∈ maximalIdeal R := Ideal.sub_mem _ A.supporting.mem c.ht
    have hq : ordinaryMap θ Q (algebraMap R S₀ d) = 0 := by
      change Q.q (algebraMap R S₀ (A.supporting.t - c.t)) = 0
      rw [map_sub (algebraMap R S₀),map_sub Q.q,h₁,h₀,sub_self]
    obtain ⟨n,kill⟩ := Series.finite_nil k (V:=I) (maximalIdeal R) (maximalIdeal_le_jacobson ⊥)
    have he : d^n • algebraMap R S₀ d = 0 :=
      congrArg (fun y : I => (y.val : S₀))
        (kill ⟨algebraMap R S₀ d,hq⟩ (d^n) (Ideal.pow_mem_pow hd n))
    refine ⟨n+1,Subtype.ext ?_⟩
    change (algebraMap R S₀ A.supporting.t - algebraMap R S₀ c.t)^(n+1) = 0
    rw [← map_sub (algebraMap R S₀) A.supporting.t c.t]
    simpa only [Algebra.smul_def,map_pow,pow_succ] using he
  exact (radicalSpanOfNilDifference53 z w nil).trans
    (CentreAtMCM.unreducedCentreRadical51 k R S₀ c.t c.ht c.closed)

#print axioms originalOrderCechSupportingRadical53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order
end
