import HigherReconstruction.HEHom
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Any finite-dimensional representation kills a power of a local parameter
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
open FiniteQuotient FiniteQuotient.Recognition.Periodic FiniteQuotient.Recognition.Periodic.Depth
open IsLocalRing
universe u
variable {R M N A B : Type u} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
set_option maxHeartbeats 1700000



variable {K P : Type u} [Field K] [Algebra K R] [Ring P] [Algebra K P]

theorem eventually_constant [Module.Finite K P] (V : ℕ → Submodule K P)
    (h : ∀ n, V (n+1) ≤ V n) : ∃ n, V (n+1)=V n := by
  classical
  have e : ∃ d, ∃ n, Module.finrank K (V n) = d := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec e
  refine ⟨n,Submodule.eq_of_le_of_finrank_le (h n) ?_⟩
  rw [hn]
  exact Nat.find_min' e ⟨n+1,rfl⟩

theorem nil [IsLocalRing R] [Module.Finite K P] (f : R →ₐ[K] P)
    {x : R} (hx : x ∈ maximalIdeal R) : ∃ n : ℕ, f (x^n) = 0 := by
  let V (n : ℕ) := LinearMap.range (f.toLinearMap.comp (LinearMap.mulLeft K (x^n)))
  have mono (n : ℕ) : V (n+1) ≤ V n := by
    rintro z ⟨a,rfl⟩
    exact ⟨x*a,by change f (x^n*(x*a)) = f (x^(n+1)*a);rw [pow_succ,mul_assoc]⟩
  obtain ⟨n,h⟩ := eventually_constant V mono
  have hc : f (x^n) ∈ V (n+1) := by
    rw [h]
    exact ⟨1,by change f (x^n*1)=_;rw [mul_one]⟩
  obtain ⟨a,ha⟩ := hc
  change f (x^(n+1)*a) = f (x^n) at ha
  have hu : IsUnit (1-x*a) := (isUnit_or_isUnit_one_sub_self _).resolve_left
    ((maximalIdeal R).mul_mem_right a hx)
  refine ⟨n,(hu.map f).mul_left_inj.mp ?_⟩
  rw [zero_mul,←map_mul,mul_sub,mul_one,←mul_assoc,←pow_succ,map_sub,ha,sub_self]

#print axioms nil

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

