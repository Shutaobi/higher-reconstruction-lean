import HigherReconstruction.OddRoofPeriod
/-! The strict Laurent coordinate change is the tensor product of a
finite exterior-coordinate matrix with the character n ↦ cⁿ. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

section Placement
omit [CharZero k]
variable {T : Type*}
def place (n : ℤ) : Letters k T →ₗ[k] Letters k (T × ℤ) :=
  Finsupp.lmapDomain k k (fun a => (a,n))

theorem place_single (n : ℤ) (a : T) (r : k) :
    place n (Finsupp.single a r) = Finsupp.single (a,n) r := Finsupp.mapDomain_single

theorem forget_place (n : ℤ) (x : Letters k T) : forget (place n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single a r => rw [place_single,forget_single]

theorem place_forget (n : ℤ) {x : Letters k (T × ℤ)} (h : ∀ t ∈ x.support, t.2 = n) :
    place n (forget x) = x := by
  conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single x]
  apply Finsupp.sum_congr
  rintro ⟨t,i⟩ hi
  have e : i = n := h _ hi
  rw [forget_single,place_single,← e]

theorem shift_place (n : ℤ) (x : Letters k T) : shift n (place 0 x) = place n x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single a r => rw [place_single,shift_single,place_single,zero_add]

end Placement
variable (P : Palette k I) (R : Palette k J)
theorem preserves (a : E P) (b : E R) (h : b ∈ (letters L P R (Finsupp.single a 1)).support) :
    R.g b.1 = P.g a.1 ∧ b.2 = a.2 := by
  have hg : wt false R.g b = wt false P.g a := Unary.Taylor.linear_weight P.evenFrame R.evenFrame L _ _ h
  have ho : R.size b.1 = P.size a.1 := Unary.Taylor.linear_count P.evenFrame R.evenFrame L _ _ h
  have he : R.g b.1 = P.g a.1 := by rw [Palette.g,Palette.g,ho]
  rw [wt,wt,step,he] at hg
  exact ⟨he,by omega⟩

def matrix : Letters k P.S →ₗ[k] Letters k R.S :=
  forget.comp ((letters L P R).toLinearMap.comp (place 0))

theorem base_linear (x : Letters k P.S) :
    letters L P R (place 0 x) = place 0 (matrix L P R x) := by
  have s (a : P.S) : letters L P R (place 0 (Finsupp.single a 1)) =
      place 0 (matrix L P R (Finsupp.single a 1)) := by
    change _ = place 0 (forget (letters L P R (place 0 (Finsupp.single a 1))))
    rw [place_single]
    exact (place_forget 0 fun b hb => (preserves L P R (a,0) b hb).2).symm
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,s,map_smul,map_smul]

theorem value (n : ℤ) (x : Letters k P.S) :
    letters L P R (place n x) = ((evenScalar L)^n).val • place n (matrix L P R x) := by
  rw [← shift_place,shift_equiv,base_linear,shift_place]

theorem letters_symm : letters L.symm R P = (letters L P R).symm := rfl

theorem roundtrip (x : Letters k P.S) :
    matrix L.symm R P (matrix L P R x) = x := by
  change forget (letters L.symm R P (place 0 (matrix L P R x))) = x
  rw [← base_linear,letters_symm,LinearEquiv.symm_apply_apply,forget_place]

def finiteLinear : Letters k P.S ≃ₗ[k] Letters k R.S where
  toLinearMap := matrix L P R
  invFun := matrix L.symm R P
  left_inv := roundtrip L P R
  right_inv := roundtrip L.symm R P

#print axioms preserves
#print axioms base_linear
#print axioms value
#print axioms finiteLinear
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
