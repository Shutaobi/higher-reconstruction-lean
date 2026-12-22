import HigherReconstruction.PeifferRegularNakayama

/-!
# Lifting a kernel retraction through a central local parameter
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Central
open IsLocalRing
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 600000
variable {R A B : Type u} [CommRing R] [Ring A] [Ring B] [Algebra R A]
    {M N : Type u} [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
    {t : R} {ρ : A →+* B}


variable [IsLocalRing R] [IsNoetherianRing R] [Module R M] [IsScalarTower R A M]
    [Module.Finite R M]

theorem near_identity (ht : t ∈ maximalIdeal R) (φ : M →ₗ[A] M)
    (near : ∀ x, ∃ y, t • y = x - φ x) : Function.Bijective φ := by
  let g := φ.restrictScalars R
  let U := LinearMap.range g
  let v := U.mkQ
  have z : (⊤ : Submodule R (M ⧸ U)) = ⊥ := by
    apply Module.Finite.fg_top.eq_bot_of_le_jacobson_smul
    rw [←Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top]
    intro y _
    obtain ⟨x,rfl⟩ := (show Function.Surjective v from U.mkQ_surjective) y
    obtain ⟨a,e⟩ := near x
    have hφ : v (φ x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨x,rfl⟩
    have he : t • v a = v x := by rw [←map_smul,e,map_sub,hφ,sub_zero]
    rw [←he]
    exact Submodule.smul_mem_smul ht (Submodule.mem_top (x:=v a))
  have onto : Function.Surjective g := by
    intro x
    have h : v x ∈ (⊥ : Submodule R (M ⧸ U)) := by rw [←z];exact Submodule.mem_top
    exact (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot R).mp h)
  exact ⟨IsNoetherian.injective_of_surjective_endomorphism g onto,onto⟩

#print axioms near_identity

end HigherReconstruction.FiniteQuotient.Central

