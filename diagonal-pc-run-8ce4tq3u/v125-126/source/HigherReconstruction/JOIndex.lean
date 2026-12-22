import HigherReconstruction.HHBarCharHExtUnaryLeading

/-!
# Acquire an initial strict coordinate map from the recovered residual count

This map is only used to establish a coefficient law before choosing the
actual comparison arrow. It is not used as the latter arrow's linear term.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Reindex
open FormalDiagonalHessian ExteriorCoordinates Intrinsic
variable {k I J : Type} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] (e : I ≃ J)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6500

def onExterior (k : Type) [Field k] :
    Exterior k I ≃ₐ[Periodic k] Exterior k J :=
  exteriorCongr (piCongr (Periodic k) e)

omit [Fintype I] [Fintype J] in
theorem letter (i : I) : onExterior e k (theta k i) = theta k (e i) := by
  rw [theta,theta,onExterior,exteriorCongr_creation]
  congr 1
  funext j
  change (Pi.single i (1 : Periodic k) : I → Periodic k) (e.symm j) =
    (Pi.single (e i) 1 : J → Periodic k) j
  by_cases h : j = e i
  · subst j
    rw [Equiv.symm_apply_apply,Pi.single_eq_same,Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (mt (Equiv.symm_apply_eq e).mp h),Pi.single_eq_of_ne h]

theorem weighted {n : ℤ} {x : Exterior k I} (h : x ∈ piece k I n) :
    onExterior e k x ∈ piece k J n := by
  refine HExt.induction (fun m y => onExterior e k y ∈ piece k J m) ?_ ?_ ?_ h
  · intro m a ha
    rw [AlgEquiv.commutes]
    exact piece_laurent ha
  · intro m y z hy hz
    rw [map_add]
    exact (piece k J m).add_mem hy hz
  · intro m i y hy
    rw [map_mul,letter]
    have p := piece_mul (theta_one (e i)) hy
    rwa [show 1+(m-1)=m by omega] at p

theorem weighted_iff (n : ℤ) (x : Exterior k I) :
    x ∈ piece k I n ↔ onExterior e k x ∈ piece k J n := by
  refine ⟨weighted e,fun h => ?_⟩
  have p : (onExterior e k).symm (onExterior e k x) ∈ piece k I n := weighted e.symm h
  rwa [AlgEquiv.symm_apply_apply] at p

def map (k : Type) [Field k] : Total k (Exterior k I) (Exterior k J) where
  e := (onExterior e k).toLinearEquiv.restrictScalars k
  mul := map_mul (onExterior e k)

def strict (k : Type) [Field k] [CharZero k] :
    Strict (evenWeights k I) (evenWeights k J) :=
  (evenNormal (map e k) (weighted_iff e)).toStrict

#print axioms onExterior
#print axioms letter
#print axioms weighted
#print axioms weighted_iff
#print axioms map
#print axioms strict
end HigherReconstruction.Characteristic.K.HExt.Unary.Reindex

