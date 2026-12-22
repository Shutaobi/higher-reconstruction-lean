import HigherReconstruction.DiagonalVectorCocycle

/-! # Bracket of the corrected vector field with a scalar zero-ary cocycle -/
noncomputable section
namespace HigherReconstruction.Characteristic
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalBar
variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
    {D : RawDG k g}
namespace Corrected
variable (a : L k A →ₗ[k] L k A)
namespace Data
variable (P : Data D)

theorem comm_put {z : L k A} (hz : Grade g p z) :
    comm 0 p P.op (put g p z) = put g p (P.a z) := by
  rw [op,comm_sub_left,constants_commute g 0 p P.y z (letter_grade P.odd) (letter_grade hz),
    sub_zero]
  have c := (unary_form _ P.grades).comm (put_form _ _ _ (letter_grade hz))
  rw [zero_add] at c
  apply Relative.ext c.2 (put_relative _ _ _) rfl (signOp_one _ _)
  apply LinearMap.ext
  intro v
  rw [LinearMap.comp_apply,LinearMap.comp_apply,comm,LinearMap.sub_apply,
    LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_sub,
    unary_read,put_read,map_smul,map_smul,put_read,
    (unary_form _ P.grades).counit_zero,zero_smul,smul_zero,sub_zero,put_read]

theorem bracket {z : L k A} (hz : Grade g (-1) z)
    (x y : D.bar.cycles (-1)) (hx : x.val = put g (-1) z)
    (hy : y.val = put g (-1) (P.a z)) :
    D.bar.bracket 0 (-1) (D.bar.cls 0 P.cycle) (D.bar.cls (-1) x) = D.bar.cls (-1) y := by
  rw [AlgebraBar.bracket_mk]
  apply congrArg (D.bar.cls (-1))
  apply Subtype.ext
  rw [AlgebraBar.chainBracket_val,hx,hy]
  exact P.comm_put hz

theorem none {z : L k A} (hz : Grade g (-1) z)
    (x : D.bar.cycles (-1)) (hx : x.val = put g (-1) z) (e : P.a z = 0) :
    D.bar.bracket 0 (-1) (D.bar.cls 0 P.cycle) (D.bar.cls (-1) x) = 0 := by
  rw [← map_zero (D.bar.cls (-1))]
  exact P.bracket hz x 0 hx (by rw [e,remove_null]; rfl)

#print axioms comm_put
#print axioms bracket
#print axioms none
end Data
end Corrected
end HigherReconstruction.Characteristic
end
