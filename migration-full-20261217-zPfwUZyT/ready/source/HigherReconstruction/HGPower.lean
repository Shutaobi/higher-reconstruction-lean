import HigherReconstruction.HGNil

/-!
# Scalar powers vanish modulo t and an actual finite-free factorization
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
  [Module K M] [IsScalarTower K R M]

theorem free_power [IsLocalRing R] [Module.Finite K P]
    {t x : R} (hx : x ∈ maximalIdeal R) (f : Stable R M →ₐ[K] P)
    (ker : ∀ a, f a=0 → ∃ b, a=t • b) : NullPower M t x := by
  let g := f.comp (IsScalarTower.toAlgHom K R (Stable R M))
  obtain ⟨n,hn⟩ := nil g hx
  obtain ⟨b,hb⟩ := ker (algebraMap R (Stable R M) (x^n)) hn
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨n,a,(stable_zero _).mp ?_⟩
  let π := Ideal.Quotient.mkₐ R (freeIdeal R M)
  have he : π (x^n • (1 : Module.End R M) - t • a) = 0 := by
    rw [map_sub,map_smul,map_smul,map_one,Algebra.smul_def,mul_one,hb]
    exact sub_self _
  exact he

#print axioms free_power

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift

