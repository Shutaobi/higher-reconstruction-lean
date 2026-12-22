import HigherReconstruction.GZEndBasic
/-! The radical-adic topology on the original unital ring has actual finite
dimensional quotients at every power, not just a finite first semisimple quotient. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.AdicRadical
open CompletedBarAdicTower CompletedBarFiniteAdic
universe u
variable {k R A : Type u} [Field k] [CommRing R] [kR : Algebra k R] [rLocal : IsLocalRing R]
    [Ring A] [Algebra k A] [rA : Algebra R A] [tower : IsScalarTower k R A]
    [rNoeth : IsNoetherianRing R] [aFinite : Module.Finite R A]
    [resFinite : FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
    [rComplete : IsAdicComplete (IsLocalRing.maximalIdeal R) R]
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000
local notation "𝓂" => IsLocalRing.maximalIdeal R

include kR rLocal rA tower rNoeth aFinite resFinite rComplete in
theorem radical_jet_finite (n : ℕ) :
    FiniteDimensional k (A ⧸ (radical A)^n) := by
  letI : IsAdicComplete 𝓂 A := finite_complete 𝓂 A (IsLocalRing.maximalIdeal_le_jacobson _)
  letI : FiniteDimensional k (actualJet R A 𝓂 n) := actual_finite k R A 𝓂 n
  have inc : jetIdeal 𝓂 n ≤ (radical A)^n := by
    rw [jet_pow]
    exact Ideal.pow_right_mono (jet_inclusion 𝓂) n
  let f : actualJet R A 𝓂 n →ₐ[k] (A ⧸ (radical A)^n) :=
    Ideal.Quotient.liftₐ (jetIdeal 𝓂 n) (Ideal.Quotient.mkₐ k ((radical A)^n))
      (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (inc hx))
  apply Module.Finite.of_surjective f.toLinearMap
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k ((radical A)^n) x
  exact ⟨actualReduction k R A 𝓂 n y,rfl⟩

#print axioms radical_jet_finite
end HigherReconstruction.PCDual.GZ.AdicRadical

