import HigherReconstruction.D5GeoOddGround

/-!
For the specified quotient and any compatible parameter in the local
ring, its kernel in a relabeled algebra is exactly the maximal-ideal
power torsion. No finite-dimensionality of the whole algebra is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Odd
open ResidueDual
universe u

namespace Ground
variable {K T A B : Type u} [Field K] [CommRing T] [Algebra K T] [Ring A] [Algebra K A]
    [Algebra T A] [IsScalarTower K T A] [Ring B] [Algebra K B]
    (q : A →ₐ[K] B) (onto : Function.Surjective q)

open IsLocalRing
variable {D : Type u} [Ring D] [Algebra K D] [Algebra (O K) D] [IsScalarTower K (O K) D]
    (φ : A ≃ₐ[K] B) (Q : Parameter K B D)

omit [Algebra K T] [IsScalarTower K T A] in
theorem ker_small :
    Module.Finite K (LinearMap.ker (Q.q.comp φ.toAlgHom).toLinearMap) := by
  letI := Q.small
  let g : LinearMap.ker (Q.q.comp φ.toAlgHom).toLinearMap →ₗ[K]
      LinearMap.ker Q.q.toLinearMap :=
    (φ.toLinearMap.comp (LinearMap.ker (Q.q.comp φ.toAlgHom).toLinearMap).subtype).codRestrict
      (LinearMap.ker Q.q.toLinearMap) (fun x => x.property)
  exact Module.Finite.of_injective g (fun _ _ e => Subtype.ext (φ.injective (congrArg Subtype.val e)))

omit [Algebra K T] [IsScalarTower K T A] in
include Q in
theorem regular (x : D) (n : ℕ) (h : (PowerSeries.X : O K)^n • x=0) : x=0 := by
  apply Q.basis.repr.injective
  refine Finsupp.ext fun i => ?_
  have e := congrArg (fun y => Q.basis.repr y i) h
  dsimp only at e
  rw [map_smul,Finsupp.smul_apply,smul_eq_mul,map_zero,Finsupp.zero_apply] at e
  rw [map_zero,Finsupp.zero_apply]
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)

variable [IsLocalRing T]
theorem kernel (t : T) (ht : t ∈ maximalIdeal T)
    (hy : Q.q (φ (algebraMap T A t))=algebraMap (O K) D PowerSeries.X) (x : A) :
    Q.q (φ x)=0 ↔ ∃ n : ℕ, Matlis.Killed ((maximalIdeal T)^n) x := by
  constructor
  · intro hx
    let W : Submodule T A := {
      carrier := {y | Q.q (φ y)=0}
      zero_mem' := by change Q.q (φ 0)=0;rw [map_zero,map_zero]
      add_mem' := fun {x y} h g => show Q.q (φ (x+y))=0 by rw [map_add,map_add,h,g,zero_add]
      smul_mem' := fun c y h => show Q.q (φ (c • y))=0 by
        rw [Algebra.smul_def,map_mul,map_mul,h,mul_zero] }
    haveI : Module.Finite K W := ker_small φ Q
    obtain ⟨n,hn⟩ := Series.finite_nil K (V:=W) (maximalIdeal T) (maximalIdeal_le_jacobson ⊥)
    exact ⟨n,fun c hc => congrArg Subtype.val (hn ⟨x,hx⟩ c hc)⟩
  · rintro ⟨n,hn⟩
    apply regular Q _ n
    have e := congrArg (fun y => Q.q (φ y)) (hn _ (Ideal.pow_mem_pow ht n))
    dsimp only at e
    rw [Algebra.smul_def,map_pow,map_mul,map_pow,map_mul,map_pow,hy,map_zero,map_zero] at e
    rw [Algebra.smul_def,map_pow]
    exact e

end Ground

end Odd
end HigherReconstruction.D5Contact.Formal.Geometry
