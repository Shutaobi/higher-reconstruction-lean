import HigherReconstruction.DiagonalBRTVKoszulOriginalShortBasisFlatRead31
import HigherReconstruction.DiagonalBRTVKoszulOriginalForwardPair31
import HigherReconstruction.DiagonalBRTVKoszulOriginalForwardTriple31
import HigherReconstruction.DiagonalBRTVKoszulOriginalBinaryUnits31

/-! The two and three input equations now apply to the one actual
short-word operator. Its binary vacuum rows vanish on the same labels.
No full Taylor identity, source square, or quartic unit is asserted. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.Characteristic.K HigherReconstruction.Characteristic.K.Axis.Residual
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation HigherReconstruction.BarCoderivation
open scoped Classical
variable {k I : Type} [Field k] [Fintype I] {b : I → P k I} (A : Retraction b)
local notation "G" => (originalShortBasisFlatRowsThroughFour31 A)
local notation "m" => (originalShortBasisOpsThroughFour31 A)
local notation "wgt" => (susp (J I))
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 130000

theorem originalShortBasisFlat_relationTwo31 {p q : ℤ} (i : J I p) (j : J I q) :
    weigh G (insertionBar wgt (-m) (word [⟨p,i⟩,⟨q,j⟩])) =
      -(Square.diff b (G [⟨p,i⟩,⟨q,j⟩]) + quadratic wgt G [⟨p,i⟩,⟨q,j⟩]) := by
  let e : p+q=(p+q-1)+1 := by omega
  exact koszulOriginalForwardPair31 A m G (fun _ => rfl) (originalShortBasisFlat_nil31 A)
    (fun n a => (originalShortBasisFlat_unary31 A n a).symm)
    e i j (originalShortM2Basis_read31 A e i j) (originalShortBasisFlat_binary31 A e i j)

theorem originalShortBasisFlat_relationThree31 {p q r : ℤ} (i : J I p) (j : J I q) (l : J I r) :
    weigh G (insertionBar wgt (-m) (word [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩])) =
      -(Square.diff b (G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]) + quadratic wgt G [⟨p,i⟩,⟨q,j⟩,⟨r,l⟩]) := by
  let eu : p+q=(p+q-1)+1 := by omega
  let ev : q+r=(q+r-1)+1 := by omega
  let el : ((p+q-1)+1)+r=((p+q+r-2)+1)+1 := by omega
  let er : p+((q+r-1)+1)=((p+q+r-2)+1)+1 := by omega
  exact koszulOriginalForwardTriple31 A m G (fun _ => rfl) (originalShortBasisFlat_nil31 A)
    (fun n a => (originalShortBasisFlat_unary31 A n a).symm)
    eu ev el er i j l
    (originalShortM2Basis_read31 A eu i j) (originalShortM2Basis_read31 A ev j l)
    (originalShortM3Basis_read31 A eu ev el er i j l)
    (originalShortBasisFlat_binary31 A eu i j) (originalShortBasisFlat_binary31 A ev j l)
    (fun a => originalShortBasisFlat_binary31 A el a l)
    (fun a => originalShortBasisFlat_binary31 A er i a)
    (originalShortBasisFlat_ternary31 A eu ev el er i j l)

theorem originalShortBasisFlat_binaryLeftUnit31 {q : ℤ} (j : J I q) :
    G [⟨0,vacuumColumn I⟩,⟨q,j⟩] = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, q = n+1 := ⟨q-1,by omega⟩
  rw [originalShortBasisFlat_binary31 A (zero_add (n+1)),
    koszulTransferF2_leftUnit31 A n (Pi.single j 1),map_zero]

theorem originalShortBasisFlat_binaryRightUnit31 {p : ℤ} (i : J I p) :
    G [⟨p,i⟩,⟨0,vacuumColumn I⟩] = 0 := by
  obtain ⟨n,rfl⟩ : ∃ n : ℤ, p = n+1 := ⟨p-1,by omega⟩
  rw [originalShortBasisFlat_binary31 A (add_zero (n+1)),
    koszulTransferF2_rightUnit31 A n (Pi.single i 1),map_zero]

#print axioms originalShortBasisFlat_relationTwo31
#print axioms originalShortBasisFlat_relationThree31
#print axioms originalShortBasisFlat_binaryLeftUnit31
#print axioms originalShortBasisFlat_binaryRightUnit31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
