import HigherReconstruction.HR67OriginalEndStableRadicalImage
import HigherReconstruction.GZAdicQuotient

/-! The square of the actual stable Jacobson radical is the image
of the square of the original End radical, through the same map.
The comparison of literal quotient maps is separate. -/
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
    Ideal.map (AlgHom.toRingHom q₀) ((radical Λ)^2) = (radical A₀)^2 := by
  let q : Λ →+* A₀ := AlgHom.toRingHom q₀
  change Ideal.map q ((radical Λ)^2) = (radical A₀)^2
  have hq : Function.Surjective q := ((Standard.C R M).laws k).onto
  have hpow : Ideal.map q ((radical Λ)^2) = (Ideal.map q (radical Λ))^2 :=
    map_power_surj q hq (radical Λ) 2
  have hJ : Ideal.map q (radical Λ) = radical A₀ :=
    originalEndRead_radical_image_eq_stable_radical D
  exact hpow.trans (congrArg (fun I : Ideal A₀ => I ^ (2 : ℕ)) hJ)

#print axioms originalEndRead_radical_square_image_eq_stable_radical_square
end HigherReconstruction.FiniteQuotient.Recognition
