import HigherReconstruction.HR67OriginalStableFirstJetArrowLayer
import HigherReconstruction.HR67OriginalEndStableRadicalSquareImage
import HigherReconstruction.HR67OriginalTransportIdealSquareQuotientProduct
import HigherReconstruction.GJBilin

/-! The literal stable first-jet arrow layer has square zero.
Name its existing quotient carrier and use the separately
typed quotient-product read, rather than reducing the stable
End quotient arithmetic during the arrow-layer proof. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical

section Carrier
variable (k R M : Type) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)

def originalStableFirstJetTypedCarrier : PCDual.GZ.Jacobi.Carrier k where
  T := A₀ ⧸ I₀
  ring := inferInstanceAs (Ring (A₀ ⧸ I₀))
  alg := inferInstanceAs (Algebra k (A₀ ⧸ I₀))

theorem originalStableFirstJetTypedCarrier_T :
    (originalStableFirstJetTypedCarrier k R M).T = (A₀ ⧸ I₀) := rfl

end Carrier

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "S₁" => (PCDual.GZ.Jacobi.Carrier.T (originalStableFirstJetTypedCarrier k R M))

theorem originalStableFirstJetArrowLayer_mul_eq_zero {u v : S₁}
    (hu : u ∈ originalStableFirstJetArrowLayer D)
    (hv : v ∈ originalStableFirstJetArrowLayer D) : u * v = 0 := by
  let j : A₀ →ₐ[k] S₁ := Ideal.Quotient.mkₐ k I₀
  obtain ⟨x, hx, hxu⟩ := originalStableFirstJetArrowLayer_lift D u hu
  obtain ⟨y, hy, hyv⟩ := originalStableFirstJetArrowLayer_lift D v hv
  have hI : I₀ = originalTransportIdealSquare (radical A₀) :=
    originalEndRead_radical_square_image_eq_stable_radical_square D
  have hxu' : j x = u := hxu
  have hyv' : j y = v := hyv
  have hp : j x * j y = (0 : S₁) :=
    idealQuotient_mk_mul_eq_zero_of_originalTransportIdealSquare
      k I₀ (radical A₀) hI (x:=x) (y:=y) hx hy
  exact (congrArg₂ (fun a b : S₁ => a * b) hxu'.symm hyv'.symm).trans hp

#print axioms originalStableFirstJetTypedCarrier_T
#print axioms originalStableFirstJetArrowLayer_mul_eq_zero
end HigherReconstruction.FiniteQuotient.Recognition
