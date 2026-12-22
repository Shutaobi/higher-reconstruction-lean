import HigherReconstruction.HR67OriginalStableFirstJetArrowLayer
import HigherReconstruction.HR67OriginalEndStableRadicalSquareImage

/-! The actual stable first-jet arrow layer has square zero.
Its representatives lie in the actual stable Jacobson radical,
whose square is the original transported ideal used by this
literal quotient. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical

private theorem mul_mem_originalTransportIdealSquare {A : Type*} [Ring A]
    (I : Ideal A) {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    x * y ∈ originalTransportIdealSquare I := by
  change x * y ∈ I ^ Nat.succ 1
  rw [Submodule.pow_succ]
  have hx' : x ∈ I ^ Nat.succ 0 := by
    rw [Submodule.pow_succ, Submodule.pow_zero]
    have h₁ : (1 : A) ∈ (1 : Ideal A) := by simp [Ideal.one_eq_top]
    simpa only [one_mul] using (Ideal.mul_mem_mul h₁ hx)
  exact Ideal.mul_mem_mul hx' hy

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)

theorem originalStableFirstJetArrowLayer_mul_eq_zero {u v : A₀ ⧸ I₀}
    (hu : u ∈ originalStableFirstJetArrowLayer D)
    (hv : v ∈ originalStableFirstJetArrowLayer D) : u * v = 0 := by
  let j : A₀ →ₐ[k] (A₀ ⧸ I₀) := Ideal.Quotient.mkₐ k I₀
  obtain ⟨x, hx, hxu⟩ := originalStableFirstJetArrowLayer_lift D u hu
  obtain ⟨y, hy, hyv⟩ := originalStableFirstJetArrowLayer_lift D v hv
  have hI : I₀ = originalTransportIdealSquare (radical A₀) :=
    originalEndRead_radical_square_image_eq_stable_radical_square D
  have hp : x * y ∈ originalTransportIdealSquare (radical A₀) :=
    mul_mem_originalTransportIdealSquare (radical A₀) hx hy
  have hi : x * y ∈ I₀ := by
    rw [hI]
    exact hp
  have hj : j (x * y) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
  calc
    u * v = j x * j y := congrArg₂ (fun a b : A₀ ⧸ I₀ => a * b) hxu.symm hyv.symm
    _ = j (x * y) := (map_mul j x y).symm
    _ = 0 := hj

#print axioms originalStableFirstJetArrowLayer_mul_eq_zero
end HigherReconstruction.FiniteQuotient.Recognition
