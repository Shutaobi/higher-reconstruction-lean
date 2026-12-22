import HigherReconstruction.HR67OriginalStableFirstJetAugment
import HigherReconstruction.HR67OriginalStableSurvivingScalarKernel
import HigherReconstruction.HR67OriginalEndStableRadicalImage

/-! The augmentation kernel in the literal stable first jet is
the actual first radical layer. On representatives of the same
quotient, membership reads exactly the stable Jacobson radical. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "χ₁" => (originalStableFirstJetAugment D)

def originalStableFirstJetArrowLayer : Submodule k (A₀ ⧸ I₀) :=
  LinearMap.ker (originalStableFirstJetAugment D).toLinearMap

theorem originalStableFirstJetArrowLayer_mk_iff (y : A₀) :
    Ideal.Quotient.mkₐ k I₀ y ∈ originalStableFirstJetArrowLayer D ↔ y ∈ radical A₀ := by
  change χ₁ (Ideal.Quotient.mkₐ k I₀ y) = 0 ↔ y ∈ radical A₀
  rw [originalStableFirstJetAugment_mk]
  let χ : A₀ →+* k := AlgHom.toRingHom (originalStableSurvivingScalar D)
  have hk : RingHom.ker χ = radical A₀ :=
    (originalStableSurvivingScalar_ker_eq_read_radical D).trans
      (originalEndRead_radical_image_eq_stable_radical D)
  change χ y = 0 ↔ y ∈ radical A₀
  rw [← hk]
  exact RingHom.mem_ker.symm

theorem originalStableFirstJetArrowLayer_lift (z : A₀ ⧸ I₀)
    (hz : z ∈ originalStableFirstJetArrowLayer D) :
    ∃ y : A₀, y ∈ radical A₀ ∧ Ideal.Quotient.mkₐ k I₀ y = z := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective k I₀ z
  exact ⟨y,(originalStableFirstJetArrowLayer_mk_iff D y).mp hz,rfl⟩

#print axioms originalStableFirstJetArrowLayer_mk_iff
#print axioms originalStableFirstJetArrowLayer_lift
end HigherReconstruction.FiniteQuotient.Recognition
