import HigherReconstruction.PeifferStableBase
import HigherReconstruction.PeifferStableReduction
import HigherReconstruction.PeifferStableDuality
import HigherReconstruction.PeifferSingularSupport

/-! # The two reductions in §5.2 at their correct geometric base

The AR side begins with the independent stable-endomorphism quotient,
not the derived quotient. Its algebra and its reduced quotient are both
identified with those of the derived model, respecting T and k. No
choice of t is made before obtaining the actual support bound.
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {T M : Type u} [CommRing T] [AddCommGroup M] [Module T M]

namespace Standard
set_option maxHeartbeats 600000
variable (k : Type u) [Field k] [Algebra k T] [Module k M] [IsScalarTower k T M]

open IsLocalRing ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian Clean.base

include k in
theorem support_eq : supportIdeal T (Stable T M) = supportIdeal T ((C T M).A k) := by
  ext a
  change algebraMap T (Stable T M) a = 0 ↔ algebraMap T ((C T M).A k) a = 0
  rw [← (actualBase k).injective.eq_iff, map_zero, AlgEquiv.commutes]

variable [IsNoetherianRing T] [Module.Finite T M]
omit [Algebra k T] [Module k M] [IsScalarTower k T M] in
theorem stable_finite : Module.Finite T (Stable T M) := by
  haveI : Module.Finite T (Module.End T M) := inferInstance
  exact Module.Finite.of_surjective (Ideal.Quotient.mkₐ T (freeIdeal T M)).toLinearMap
    (Ideal.Quotient.mkₐ_surjective T (freeIdeal T M))

attribute [local instance] stable_finite
variable [IsLocalRing T] [IsDomain T] (B : Locus T (T × M))

include k B in
theorem stableDim : DimOne (supportIdeal T (Stable T M)) := by
  rw [support_eq k]
  exact (C T M).dim k B

variable [IsAdicComplete (maximalIdeal T) T]
  (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))

abbrev source : Series.Pack k (Stable T M) := Series.chosen res (stableDim k B)

def cech : Chart k (source k B res).R := Series.chosenChart res (stableDim k B)

def target : Series.Pack k ((C T M).A k) := (source k B res).relabel (actual k)

theorem q_push (z : Module.End T M) :
    (target k B res).chart.q ((C T M).read k (push z)) =
      (source k B res).chart.q (Ideal.Quotient.mk (freeIdeal T M) z) := by
  rw [← actual_mk]
  exact congrArg (source k B res).chart.q ((actual k).symm_apply_apply _)

theorem q_clip (z : Module.End T (T × M)) :
    (target k B res).chart.q ((C T M).read k z) =
      (source k B res).chart.q (Ideal.Quotient.mk (freeIdeal T M) (clip z)) :=
  congrArg (source k B res).chart.q (actual_inv k z)

theorem source_zero (x : Stable T M) :
    (source k B res).chart.q x = 0 ↔ x ∈ smallIdeal T (Stable T M) :=
  Clean.projection_zero res (stableDim k B) x

def dualSide : Clean T (Stable T M) ≃ₐ[k] (source k B res).R :=
  Clean.equiv res (stableDim k B) (AlgEquiv.refl : Stable T M ≃ₐ[k] Stable T M) (fun _ _ => rfl)

def derivedSide : Clean T ((C T M).A k) ≃ₐ[k] (source k B res).R :=
  Clean.equiv res (stableDim k B) (actual k).symm (fun a x => map_smul (actualBase k).symm a x)

theorem target_zero (x : (C T M).A k) :
    (target k B res).chart.q x = 0 ↔ x ∈ smallIdeal T ((C T M).A k) :=
  Clean.ker res (stableDim k B) (actual k).symm (fun a y => map_smul (actualBase k).symm a y) x

theorem dualSide_smul (a : T) (x : Clean T (Stable T M)) :
    dualSide k B res (a • x) = a • dualSide k B res x :=
  Clean.equiv_smul res (stableDim k B) (AlgEquiv.refl : Stable T M ≃ₐ[k] Stable T M) (fun _ _ => rfl) a x

theorem derivedSide_smul (a : T) (x : Clean T ((C T M).A k)) :
    derivedSide k B res (a • x) = a • derivedSide k B res x :=
  Clean.equiv_smul res (stableDim k B) (actual k).symm
    (fun a y => map_smul (actualBase k).symm a y) a x

#print axioms source_zero
#print axioms q_push
#print axioms target_zero
#print axioms dualSide_smul
#print axioms derivedSide_smul
end Standard
end HigherReconstruction.FiniteQuotient

