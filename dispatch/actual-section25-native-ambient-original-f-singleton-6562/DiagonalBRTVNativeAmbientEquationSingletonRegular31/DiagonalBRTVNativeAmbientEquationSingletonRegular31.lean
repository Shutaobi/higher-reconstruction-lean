import HigherReconstruction.DiagonalBRTVAffine
import HigherReconstruction.FCDrop

/-! The actual first cut is the literal equation F. Verify just the
singleton regular sequence in the ambient ring, not its extension. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open FormalDiagonalHessian
open HigherReconstruction.FiniteQuotient.Recognition.Periodic

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] {F : P k I}

theorem actualAmbientEquation_singletonRegular31 (a : Affine F)
    (hF : F ∈ IsLocalRing.maximalIdeal (P k I)) :
    Depth.Regular (P k I) [F] := by
  refine ⟨?_, 1, ?_⟩
  · rw [Depth.Weak]
    refine ⟨trivial, ?_⟩
    intro x hx
    have hz : F • x = 0 :=
      (Depth.nil (S:=P k I) (M:=P k I) (F • x)).mp hx
    apply (Depth.nil (S:=P k I) (M:=P k I) x).mpr
    apply a.nonzerodivisor
    change F * x = F * 0
    simpa only [smul_eq_mul, mul_zero] using hz
  · intro h
    rw [Depth.scalar [F]] at h
    change (1 : P k I) ∈ ((⊥ : Ideal (P k I)) ⊔ Ideal.span ({F} : Set (P k I))) at h
    rw [bot_sup_eq] at h
    have hi : Ideal.span ({F} : Set (P k I)) ≤ IsLocalRing.maximalIdeal (P k I) :=
      (Ideal.span_singleton_le_iff_mem _).mpr hF
    have h1 := hi h
    change ¬ IsUnit (1 : P k I) at h1
    exact h1 isUnit_one

#print axioms actualAmbientEquation_singletonRegular31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
