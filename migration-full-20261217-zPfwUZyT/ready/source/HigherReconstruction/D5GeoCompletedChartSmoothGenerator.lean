import HigherReconstruction.D5GeoCompletedChartSameGenerator

/-! Specialize the comparison on any augmentation to the actual
stalkwise matrix test. The extension implication below is precisely
the conclusion of pushed_on_original at the given f for variable M;
no action on a fixed column is taken to be globally bijective. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
open GenericDoubleRoot Singular
universe u
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 52000
set_option maxRecDepth 7200

variable {K : Type u} [Field K] {c : K}
local notation "R" => Local.BaseRing c

theorem from_smooth {Γ A : Type u} [Ring Γ] [Ring A] [Algebra R Γ] [Algebra R A]
    (f : Γ →ₐ[R] A) (p : Γ) (hf : Function.Bijective f)
    (b : Scalar R (f p)) (chart : SmoothChart c (f p))
    (extend : ∀ (M : Type u) [AddCommGroup M] [Module R M]
      (u : A →ₐ[R] Module.End R (R × M))
      (j : (R × M) →ₗ[R] A), (∀ x, u (j x) (1,0) = x) →
      Zariski.Off c (X:=A) (Y:=Module.End R (R × M)) u.toLinearMap →
      Function.Bijective (u.comp f)) :
    SameGenerator f p b :=
  same_generator f p b hf
    (extend ↥(rest R (f p)) b.push (put R (f p)) b.push_one
      (Scalar.off_smooth (c:=c) (A:=A) (e:=f p) b chart))

#print axioms from_smooth
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Column
