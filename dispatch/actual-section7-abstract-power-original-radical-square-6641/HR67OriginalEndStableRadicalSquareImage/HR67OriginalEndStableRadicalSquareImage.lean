import HigherReconstruction.HR67OriginalEndStableRadicalImage
import HigherReconstruction.HR67OriginalTransportIdealSquare

/-! The same exact ideal squares on the actual Corner.read, read
through the definitionally equal generic power to avoid re-elaborating
the scalar tower on the presented stable End carrier. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)

theorem originalEndRead_radical_square_image_eq_stable_radical_square
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) :
    Ideal.map (AlgHom.toRingHom q₀) (originalTransportIdealSquare (radical Λ)) =
      originalTransportIdealSquare (radical A₀) := by
  let q : Λ →+* A₀ := AlgHom.toRingHom q₀
  have hq : Function.Surjective q := ((Standard.C R M).laws k).onto
  have hJ : Ideal.map q (radical Λ) = radical A₀ :=
    originalEndRead_radical_image_eq_stable_radical D
  exact ringHom_map_originalTransportIdealSquare_of_map_eq q hq (radical Λ) (radical A₀) hJ

#print axioms originalEndRead_radical_square_image_eq_stable_radical_square
end HigherReconstruction.FiniteQuotient.Recognition
