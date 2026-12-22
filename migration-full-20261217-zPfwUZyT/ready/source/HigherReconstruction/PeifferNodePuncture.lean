import HigherReconstruction.PeifferSingularSupport
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The support of a finite algebra isomorphic to the formal line is not closed-point-only

We use the actual structure map T → A, not a chosen subalgebra of the base.
In particular we do not assume a geometric contraction dominates any curve. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Puncture
open PowerSeries IsLocalRing Series
universe u
variable {k T A : Type u} [Field k] [CommRing T] [Ring A] [Algebra k T]
  [Algebra k A] [Algebra T A] [IsScalarTower k T A]
  [IsLocalRing T] [IsNoetherianRing T] [Module.Finite T A]

omit [Algebra k T] [IsScalarTower k T A] [IsLocalRing T] [IsNoetherianRing T]
  [Module.Finite T A] in
theorem prime (θ : A ≃ₐ[k] O k) : (supportIdeal T A).IsPrime := by
  have e : supportIdeal T A = RingHom.ker (θ.toRingHom.comp (algebraMap T A)) := by
    ext x
    rw [supportIdeal,RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply]
    exact (map_eq_zero_iff θ θ.injective).symm
  rw [e]
  exact RingHom.ker_isPrime _

theorem finite_on_point (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T)))
    (point : maximalIdeal T ≤ supportIdeal T A) : Module.Finite k A := by
  haveI : Module.Finite k (A ⧸ fibre k A (0:T)) :=
    fibre_from_power (n:=1) res (by rw [pow_one]; exact point.trans le_sup_left)
  have h : fibre k A (0:T) ≤ LinearMap.ker (LinearMap.id : A →ₗ[k] A) := by
    rintro x ⟨y,rfl⟩
    change (0:T) • y = 0
    exact zero_smul T y
  apply Module.Finite.of_surjective ((fibre k A (0:T)).liftQ LinearMap.id h)
  exact fun x => ⟨(fibre k A (0:T)).mkQ x,rfl⟩

theorem line_infinite (k : Type u) [Field k] : ¬Module.Finite k (O k) := by
  intro h
  let f : O k →ₗ[k] O k := LinearMap.mul k _ X
  have inj : Function.Injective f := fun _ _ h => mul_left_cancel₀ X_ne_zero h
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective inj 1
  change X*y=1 at hy
  have z := congrArg constantCoeff hy
  rw [map_mul,constantCoeff_X,zero_mul,map_one] at z
  exact zero_ne_one z

theorem punctured (θ : A ≃ₐ[k] O k)
    (res : Function.Surjective (algebraMap k (T ⧸ maximalIdeal T))) :
    supportIdeal T A < maximalIdeal T := by
  haveI := prime (T:=T) θ
  refine lt_of_le_not_ge (le_maximalIdeal_of_isPrime _) (fun h => line_infinite k ?_)
  haveI := finite_on_point res h
  exact Module.Finite.of_surjective θ.toLinearMap θ.surjective

#print axioms prime
#print axioms punctured
end HigherReconstruction.ResidueDual.Node.Puncture

