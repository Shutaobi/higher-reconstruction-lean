import HigherReconstruction.PeifferIsolatedSupport

/-!
# Finite-dimensional algebras over a local coefficient ring have closed-point support
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open IsLocalRing ResidueDual.Series Standard
open scoped Classical
universe u

variable {T : Type u} [CommRing T] (k : Type u) [Field k] [Algebra k T]

theorem finite_prime (A : Type u) [Ring A] [Algebra k A] [Algebra T A] [IsScalarTower k T A]
    [Module.Finite k A] (P : Ideal T) (hp : supportIdeal T A ≤ P) :
    Module.Finite k (T ⧸ P) := by
  let I := supportIdeal T A
  let L := Ideal.Quotient.liftₐ I (IsScalarTower.toAlgHom k T A) (fun _ h => h)
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  letI : Module.Finite k (T ⧸ I) := Module.Finite.of_injective L.toLinearMap hL
  let F := Ideal.Quotient.factorₐ k hp
  apply Module.Finite.of_surjective F.toLinearMap
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨Ideal.Quotient.mk I a,rfl⟩

theorem finite_closed [IsLocalRing T] (A : Type u) [Ring A] [Algebra k A]
    [Algebra T A] [IsScalarTower k T A] [Module.Finite k A]
    (P : Ideal T) [P.IsPrime] (hp : supportIdeal T A ≤ P) :
    P = maximalIdeal T := by
  letI := finite_prime k A P hp
  apply le_antisymm (le_maximalIdeal_of_isPrime P)
  intro x hx
  by_contra h
  let ρ := Ideal.Quotient.mk P
  have hn : ρ x ≠ 0 := fun he => h (Ideal.Quotient.eq_zero_iff_mem.mp he)
  let L := LinearMap.mulLeft k (ρ x)
  have hin : Function.Injective L := fun _ _ eq => mul_left_cancel₀ hn eq
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hin 1
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective y
  have he : ρ (1 - x*t) = 0 := by
    rw [map_sub,map_one,map_mul]
    exact sub_eq_zero.mpr hy.symm
  have hq : 1 - x*t ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp he
  have hz := (maximalIdeal T).add_mem (le_maximalIdeal_of_isPrime P hq)
    ((maximalIdeal T).mul_mem_right t hx)
  rw [sub_add_cancel] at hz
  exact (show ¬ IsUnit (1:T) from hz) isUnit_one

#print axioms finite_prime
#print axioms finite_closed
end HigherReconstruction.FiniteQuotient.Recognition
