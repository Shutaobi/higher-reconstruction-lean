import HigherReconstruction.HR67OriginalEndRadicalSquareMixedLeft
import HigherReconstruction.HR67OriginalEndRadicalSquareMixedRight
import HigherReconstruction.PeifferStable

/-! A kernel element of the actual Corner.read has zero surviving
corner in the original radical-square jet. The mixed blocks are
the independently checked one-sided reads on this same quotient. -/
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

/-- Every actual term factoring through the deleted free vertex
has zero surviving corner in the original first radical jet. -/
theorem originalEndRadicalSquare_survivingCorner_zero
    (D : EndAugmented (k:=k) (V:=Unit) (N:=fun _ : Unit => M) a)
    (x : Λ) (hx : (Standard.C R M).read k x = 0) :
    (1 - q₂ (Standard.C R M).e : Q) * q₂ x * (1 - q₂ (Standard.C R M).e : Q) = 0 := by
  let e : Λ := (Standard.C R M).e
  let j : Λ →ₐ[k] Q := q₂
  let v : Q := originalEndRadicalSquareFreeMark k R M
  let p : Q := 1 - v
  have hmark : v = j e := originalEndRadicalSquareFreeMark_mk k R M
  have hv : v * v = v := originalEndRadicalSquareFreeMark_idem k R M
  change (1 - j e) * j x * (1 - j e) = 0
  rw [← hmark]
  change p * j x * p = 0
  refine ((Standard.C R M).laws k).sums (fun z : Λ => p * j z * p = 0) ?_ ?_ ?_ x hx
  · rw [map_zero j,mul_zero,zero_mul]
  · intro u w
    let ju : Q := j u
    let jw : Q := j w
    have hl : p * ju * v ∈ D.originalArrowLayer :=
      originalEndRadicalSquare_mixedLeft_mem_arrowLayer D ju
    have hr : v * jw * p ∈ D.originalArrowLayer :=
      originalEndRadicalSquare_mixedRight_mem_arrowLayer D jw
    have hz : (p * ju * v) * (v * jw * p) = 0 :=
      D.originalArrowLayer_mul_eq_zero hl hr
    have hprod : j (u * e * w) = ju * v * jw := by
      calc
        j (u * e * w) = j (u * e) * jw := map_mul j (u * e) w
        _ = (ju * j e) * jw := congrArg (fun y : Q => y * jw) (map_mul j u e)
        _ = ju * v * jw := congrArg (fun y : Q => (ju * y) * jw) hmark.symm
    calc
      p * j (u * e * w) * p = p * (ju * v * jw) * p :=
        congrArg (fun y : Q => p * y * p) hprod
      _ = p * (ju * (v * v) * jw) * p :=
        congrArg (fun y : Q => p * (ju * y * jw) * p) hv.symm
      _ = (p * ju * v) * (v * jw * p) := by simp only [mul_assoc]
      _ = 0 := hz
  · intro u w hu hw
    rw [map_add j,mul_add,add_mul,hu,hw,zero_add]

#print axioms originalEndRadicalSquare_survivingCorner_zero
end HigherReconstruction.FiniteQuotient.Recognition
