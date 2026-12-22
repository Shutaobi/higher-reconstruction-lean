import HigherReconstruction.HR67OriginalEndFirstArrowLayer
import HigherReconstruction.PeifferStable

/-! At the actual single-curve End quotient, a kernel element has zero
surviving corner in the original radical-square jet. This uses only
the original free-corner quotient laws and the square-zero arrow
layer; it does not identify the stable Jacobson radical or a path jet. -/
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

private theorem originalRingHom_idempotent_leftComplement {B C : Type}
    [Ring B] [Ring C] (f : B →+* C) (v : B) (hv : v * v = v) :
    f (1 - v) * f v = 0 := by
  have hm : f v * f v = f v :=
    (map_mul f v v).symm.trans (congrArg f hv)
  rw [map_sub f,map_one f,sub_mul,one_mul,hm,sub_self]

/-- Two radical mixed blocks have zero product in the first jet.
Hence no term through the deleted free vertex has a surviving corner. -/
theorem originalEndRadicalSquare_survivingCorner_zero
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    (x : Λ) (hx : (Standard.C R M).read k x = 0) :
    (1 - q₂ (Standard.C R M).e : Q) * q₂ x * (1 - q₂ (Standard.C R M).e : Q) = 0 := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →ₐ[k] Q := q₂
  let v : Q := j e
  let p : Q := 1 - v
  let s : Q →ₐ[k] (Option Unit → k) := D.radicalSquareRead
  change p * j x * p = 0
  let laws := (Standard.C R M).laws k
  have he : e * e = e := laws.idem
  have hv : v * v = v := by
    change j e * j e = j e
    rw [← map_mul,he]
  have hpv : s p * s v = 0 :=
    originalRingHom_idempotent_leftComplement s.toRingHom v hv
  have hvp : s v * s p = 0 := (mul_comm _ _).trans hpv
  have leftArrow (u : Λ) : p * j u * v ∈ D.originalArrowLayer := by
    change s (p * j u * v) = 0
    calc
      _ = (s p * s (j u)) * s v := by rw [map_mul,map_mul]
      _ = (s p * s v) * s (j u) := mul_right_comm _ _ _
      _ = 0 := by rw [hpv,zero_mul]
  have rightArrow (u : Λ) : v * j u * p ∈ D.originalArrowLayer := by
    change s (v * j u * p) = 0
    calc
      _ = (s v * s (j u)) * s p := by rw [map_mul,map_mul]
      _ = (s v * s p) * s (j u) := mul_right_comm _ _ _
      _ = 0 := by rw [hvp,zero_mul]
  refine laws.sums (fun z : Λ => p * j z * p = 0) ?_ ?_ ?_ x hx
  · rw [map_zero,mul_zero,zero_mul]
  · intro u w
    calc
      p * j (u * e * w) * p = p * j u * v * j w * p := by
        change p * j (u * e * w) * p = p * j u * j e * j w * p
        simp only [map_mul,mul_assoc]
      _ = p * j u * (v * v) * j w * p := by rw [hv]
      _ = (p * j u * v) * (v * j w * p) := by simp only [mul_assoc]
      _ = 0 := D.originalArrowLayer_mul_eq_zero (leftArrow u) (rightArrow w)
  · intro u w hu hw
    rw [map_add,mul_add,add_mul,hu,hw,zero_add]

#print axioms originalEndRadicalSquare_survivingCorner_zero
end HigherReconstruction.FiniteQuotient.Recognition
end
