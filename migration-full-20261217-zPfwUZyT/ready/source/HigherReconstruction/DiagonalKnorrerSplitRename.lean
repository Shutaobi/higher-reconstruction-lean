import HigherReconstruction.DiagonalKnorrerTowers
import HigherReconstruction.HHBarCharHExtPolarFinite
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open BRTV.Hyperbolic
namespace Split
universe u v w
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] (A : Split k I J)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 145000

section
variable {L : Type u} [Fintype L]

omit [DecidableEq I] [Fintype L] in
theorem label_safe (e : I → L) :
    HasSubst (fun i : I => (X (e i) : MvPowerSeries L k)) :=
  hasSubst_of_constantCoeff_zero (fun _ => constantCoeff_X _)

def labelSubst (k : Type u) [Field k] (e : I → L) :
    MvPowerSeries I k →ₐ[k] MvPowerSeries L k :=
  substAlgHom (label_safe e)

omit [DecidableEq I] in
theorem label_back (e : I ≃ L) :
    (labelSubst k e.symm).comp (labelSubst k e) = AlgHom.id k (MvPowerSeries I k) := by
  apply AlgHom.ext
  intro x
  rw [AlgHom.comp_apply,labelSubst,labelSubst,substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (label_safe e) (label_safe e.symm)]
  have a : (fun i => MvPowerSeries.subst (fun j => X (e.symm j)) (X (e i) : MvPowerSeries L k)) =
      (X : I → MvPowerSeries I k) := by
    funext i
    rw [subst_X (label_safe e.symm),Equiv.symm_apply_apply]
  rw [a,subst_self]
  rfl

def labelEquiv (k : Type u) [Field k] (e : I ≃ L) :
    MvPowerSeries I k ≃ₐ[k] MvPowerSeries L k :=
  AlgEquiv.ofAlgHom (labelSubst k e) (labelSubst k e.symm)
    (label_back e.symm) (label_back e)

omit [DecidableEq I] in
theorem label_X (e : I ≃ L) (i : I) :
    labelEquiv k e (X i) = X (e i) :=
  substAlgHom_X (label_safe e) i

theorem label_order [DecidableEq L] (e : I ≃ L) {n : ℕ} {x : MvPowerSeries I k}
    (hx : x ∈ IsLocalRing.maximalIdeal (MvPowerSeries I k)^n) :
    labelEquiv k e x ∈ IsLocalRing.maximalIdeal (MvPowerSeries L k)^n := by
  refine map_order (labelEquiv k e).toAlgHom.toRingHom ?_ hx
  intro i
  change constantCoeff (labelEquiv k e (X i)) = 0
  rw [label_X,constantCoeff_X]
end

#print axioms label_X
#print axioms label_back
#print axioms label_order

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end

