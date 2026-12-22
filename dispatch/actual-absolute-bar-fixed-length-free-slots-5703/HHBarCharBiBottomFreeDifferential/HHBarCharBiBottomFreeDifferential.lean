import HigherReconstruction.HHBarCharBiDifferential

/-! The length-zero middle differential on the same two-ended bar.
Undoing the suspended right letter yields exactly the ordinary
differential on both exterior letters, with the left Koszul sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem bd_empty_middle_twoEnds (a c : L k A) :
    bd D (letter a * 1 * letter (θ g 1 c)) =
      letter (D.d a) * 1 * letter (θ g 1 c) +
      letter (θ g 1 a) * 1 * letter (θ g 1 (D.d c)) := by
  rw [bd_cell,left_one,D.b_zero,parity_one,right_one,theta_d,sign_one,
    neg_one_smul,map_neg,mul_neg]
  simp only [zero_mul,mul_zero,add_zero,sub_neg_eq_add]

#print axioms bd_empty_middle_twoEnds
end HigherReconstruction.Characteristic.DiagonalBar
