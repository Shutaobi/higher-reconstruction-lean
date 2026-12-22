import HigherReconstruction.GYOrder
import HigherReconstruction.HR67OriginalRawFullPathEndHom

/-! The fixed supplied original Raw map respects all powers of the
original path augmentation ideal into the radical powers of the same
marked target End. Neither field is read on H⁰. -/

noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition

open Standard IsLocalRing
open PCDual PCDual.Unbounded PCDual.Joint PCDual.Ordinary PCDual.GZ PCDual.GZ.Literal PCTensor
open CompletedQuotient CompletedGinzburg
open PCDual.GZ.OriginalTensorWords PCDual.GZ.AdicRadical
open scoped Classical

variable {k R M J : Type} [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
    [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    [FiniteDimensional k (R ⧸ maximalIdeal R)]
    {a : M ≃ₗ[R] ∀ _ : Unit, M}
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    {q : GradedQuiver (Option Unit) J}
    (E : CoefficientDifferential (k:=k) (PCDual.GZ.gamma q))

attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Λ" => Module.End R (R × M)
local notation "Γq" => PCDual.GZ.gamma q
local notation "A" => OriginalFullPathRing k (PCDual.GZ.gamma q)
local notation "𝔞" => originalFullPathAugmentationIdeal (k:=k) (PCDual.GZ.gamma q)

variable (F : (Raw.forget (Canonical.start R ((Standard.C R M).data k))).data.Hom (Raw.forget (E.differential.pc none)).data)

include D in
theorem originalRawFullPathEndHom_preserves_augmentation_powers (n : ℕ) (x : A)
    (hx : x ∈ 𝔞 ^ n) : originalRawFullPathEndHom E F x ∈ (radical Λ) ^ n := by
  let f : A →ₐ[k] Λ := originalRawFullPathEndHom E F
  change f x ∈ (radical Λ) ^ n
  have hj (z : A) (hz : z ∈ 𝔞) : f z ∈ radical Λ := by
    have he : originalFullPathAugment Γq z = 0 := hz
    rw [← D.kernel]
    change D.π (f z) = 0
    exact (originalRawFullPathEndHom_augment E F D z).trans he
  induction n generalizing x with
  | zero =>
      rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact Submodule.mem_top
  | succ n ih =>
      rw [Ideal.IsTwoSided.pow_succ] at hx ⊢
      refine Submodule.mul_induction_on hx ?_ ?_
      · intro y hy z hz
        rw [map_mul]
        exact Ideal.mul_mem_mul (hj y hy) (ih z hz)
      · intro y z hy hz
        rw [map_add]
        exact Submodule.add_mem _ hy hz

#print axioms originalRawFullPathEndHom_preserves_augmentation_powers
end HigherReconstruction.FiniteQuotient.Recognition
end
