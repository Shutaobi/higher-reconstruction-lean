import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryTransfer31

/-! Parity factors for the exact first and second cuts of the original
three-letter transfer. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarCoderivation
variable {k : Type} [Field k]

theorem koszulCubicPrefixSucc31 (p : ℤ) :
    koszulSign k p = -(koszulSign k (p-1)) := by
  unfold koszulSign
  split <;> split <;> first | omega | ring

theorem koszulCubicPrefixAdd31 (a b : ℤ) :
    koszulSign k (a+b) = koszulSign k a * koszulSign k b := by
  unfold koszulSign
  split <;> split <;> split <;> first | omega | ring

theorem koszulCubicFrontScalar31 (p : ℤ) :
    koszulSign k (p-1) * koszulSign k p = -1 := by
  rw [koszulCubicPrefixSucc31 (k:=k) p,mul_neg,Characteristic.sign_square]

theorem koszulCubicRearScalar31 (p q : ℤ) :
    koszulSign k ((p-1)+(q-1)) * koszulSign k (p-1) = koszulSign k (q-1) := by
  rw [koszulCubicPrefixAdd31]
  calc
    _ = (koszulSign k (p-1) * koszulSign k (p-1)) * koszulSign k (q-1) := by ring
    _ = _ := by rw [Characteristic.sign_square,one_mul]

#print axioms koszulCubicPrefixSucc31
#print axioms koszulCubicPrefixAdd31
#print axioms koszulCubicFrontScalar31
#print axioms koszulCubicRearScalar31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
