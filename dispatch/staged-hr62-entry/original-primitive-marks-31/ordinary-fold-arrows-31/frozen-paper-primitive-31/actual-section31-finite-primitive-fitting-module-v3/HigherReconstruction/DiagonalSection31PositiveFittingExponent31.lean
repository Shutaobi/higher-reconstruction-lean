import Mathlib.RingTheory.Artinian.Ring
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! A positive Fitting exponent for a finite-dimensional vector space.
Only the installed Mathlib Artinian/Noetherian Fitting lemma is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open scoped Filter

universe u v
variable {k : Type u} [Field k] {V : Type v}
  [AddCommGroup V] [Module k V] [Module.Finite k V]

theorem finite_pow_fitting31 (f : Module.End k V) :
    ∃ n : ℕ, 0 < n ∧ IsCompl (LinearMap.ker (f^n)) (LinearMap.range (f^n)) := by
  letI : IsNoetherian k V := by
    first
    | infer_instance
    | exact isNoetherian_of_isNoetherianRing_of_finite
    | exact isNoetherian_of_isNoetherianRing_of_finite k V
  letI : IsArtinian k V := by
    first
    | infer_instance
    | let e : V ≃ₗ[k] (Fin (Module.finrank k V) → k) := (Module.finBasis k V).equivFun
      letI : IsArtinian k (Fin (Module.finrank k V) → k) := by
        first
        | infer_instance
        | exact isArtinian_pi
      first
      | exact isArtinian_of_linearEquiv e.symm
      | exact isArtinian_of_injective e.toLinearMap e.injective
  have h : ∀ᶠ n in Filter.atTop, IsCompl (LinearMap.ker (f^n)) (LinearMap.range (f^n)) := by
    first
    | exact LinearMap.eventually_isCompl_ker_pow_range_pow f
    | exact Module.End.eventually_isCompl_ker_pow_range_pow f
    | exact _root_.eventually_isCompl_ker_pow_range_pow f
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 h
  exact ⟨m+1,Nat.succ_pos _,hm _ (Nat.le_succ _)⟩

#print axioms finite_pow_fitting31
end HigherReconstruction.PointRecovery.KS
end
