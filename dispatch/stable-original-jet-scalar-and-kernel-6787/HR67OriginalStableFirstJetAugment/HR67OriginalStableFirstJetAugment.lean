import HigherReconstruction.HR67OriginalEndStableRadicalSquareImageJetMap
import HigherReconstruction.HR67OriginalStableSurvivingScalar

/-! Descend the actual surviving character to the literal stable
first jet. The square-ideal factorization uses the original
End augmentation on its actual radical-square jet. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}
  (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "J₂" => ((radical Λ)^2)
local notation "A₀" => (HigherReconstruction.FiniteQuotient.Corner.A (Standard.C R M) k)
local notation "q₀" => (HigherReconstruction.FiniteQuotient.Corner.read (Standard.C R M) k)
local notation "I₀" => (originalStableImageRadicalSquare k R M)
local notation "q₂" => (Ideal.Quotient.mkₐ k J₂)
local notation "θ₁" => (originalStableRadicalSquareImageJetMap k R M)
local notation "χ₀" => (originalStableSurvivingScalar D)

theorem originalStableImageRadicalSquare_survivingScalar_zero (y : A₀) (hy : y ∈ I₀) :
    χ₀ y = 0 := by
  let f : Λ →+* A₀ := AlgHom.toRingHom q₀
  have hf : Function.Surjective f := ((Standard.C R M).laws k).onto
  change y ∈ Ideal.map f J₂ at hy
  obtain ⟨x,hx,hxy⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hy
  have hj : q₂ x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx
  let read : Q →ₐ[k] (Option Unit → k) := D.radicalSquareRead
  have hπ : D.π x = 0 := (D.radicalSquareRead_mk x).symm.trans
    ((congrArg read hj).trans (map_zero read))
  calc
    χ₀ y = χ₀ (f x) := congrArg χ₀ hxy.symm
    _ = D.π x (some ()) := originalStableSurvivingScalar_read D x
    _ = 0 := congrFun hπ (some ())

def originalStableFirstJetAugment : (A₀ ⧸ I₀) →ₐ[k] k :=
  Ideal.Quotient.liftₐ I₀ χ₀ (fun y hy => originalStableImageRadicalSquare_survivingScalar_zero D y hy)

local notation "χ₁" => (originalStableFirstJetAugment D)

theorem originalStableFirstJetAugment_mk (y : A₀) :
    χ₁ (Ideal.Quotient.mkₐ k I₀ y) = χ₀ y := rfl

theorem originalStableFirstJetAugment_theta (z : Q) :
    χ₁ (θ₁ z) = D.radicalSquareRead z (some ()) := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective k J₂ z
  calc
    _ = χ₁ (Ideal.Quotient.mkₐ k I₀ (q₀ x)) :=
      congrArg χ₁ (originalStableRadicalSquareImageJetMap_mk k R M x)
    _ = χ₀ (q₀ x) := originalStableFirstJetAugment_mk D (q₀ x)
    _ = D.π x (some ()) := originalStableSurvivingScalar_read D x
    _ = _ := congrFun (D.radicalSquareRead_mk x).symm (some ())

#print axioms originalStableImageRadicalSquare_survivingScalar_zero
#print axioms originalStableFirstJetAugment_mk
#print axioms originalStableFirstJetAugment_theta
end HigherReconstruction.FiniteQuotient.Recognition
