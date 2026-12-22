import HigherReconstruction.HR67OriginalEndStableCornerJetKernel

/-! The literal stable image of an element has a radical-square
representative exactly when its surviving corner is zero in the
original radical-square jet. This concerns the image of the original
ideal, not an identification with the radical of the stable algebra. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition
open PCDual.GZ.AdicRadical
open scoped Classical
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [IsLocalRing R]
  {a : M ≃ₗ[R] ∀ _ : Unit, M}

local notation "Λ" => Module.End R (R × M)
local notation "Q" => OriginalEndRadicalSquareJet R M
local notation "q₂" => (Ideal.Quotient.mkₐ k ((radical Λ)^2))

theorem originalEndRadicalSquare_survivingCorner_zero_iff_sameStableImage
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a) (x : Λ) :
    (1 - q₂ (Standard.C R M).e : Q) * q₂ x * (1 - q₂ (Standard.C R M).e : Q) = 0 ↔
      ∃ y : Λ, y ∈ (radical Λ)^2 ∧ (Standard.C R M).read k y = (Standard.C R M).read k x := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →ₐ[k] Q := q₂
  let p : Q := 1 - j e
  let f : Λ →ₐ[k] (Standard.C R M).A k := (Standard.C R M).read k
  change p * j x * p = 0 ↔ ∃ y : Λ, y ∈ (radical Λ)^2 ∧ f y = f x
  constructor
  · intro hx
    let y : Λ := (1 - e) * x * (1 - e)
    have hj : j y = 0 := by
      change j ((1 - e) * x * (1 - e)) = 0
      rw [map_mul,map_mul,map_sub,map_one]
      exact hx
    refine ⟨y,Ideal.Quotient.eq_zero_iff_mem.mp hj,?_⟩
    have he : f e = 0 := ((Standard.C R M).laws k).kills
    have hp : f (1 - e) = 1 := by rw [map_sub,map_one,he,sub_zero]
    change f ((1 - e) * x * (1 - e)) = f x
    rw [map_mul,map_mul,hp,one_mul,mul_one]
  · rintro ⟨y,hy,hxy⟩
    have hz : f (x - y) = 0 := by rw [map_sub,hxy,sub_self]
    have hj : j y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
    have hs := originalEndRadicalSquare_survivingCorner_zero D (x - y) hz
    change p * j (x - y) * p = 0 at hs
    rwa [map_sub,hj,sub_zero] at hs

#print axioms originalEndRadicalSquare_survivingCorner_zero_iff_sameStableImage
end HigherReconstruction.FiniteQuotient.Recognition
end
