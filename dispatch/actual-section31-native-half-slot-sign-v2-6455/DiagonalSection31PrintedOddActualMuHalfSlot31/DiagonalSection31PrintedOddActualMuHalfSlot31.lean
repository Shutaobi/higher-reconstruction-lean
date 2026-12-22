import HigherReconstruction.DiagonalSection31PrintedOddMuUncrossed31
import HigherReconstruction.DiagonalSection31PrintedOddSlotPolynomial31
import HigherReconstruction.DiagonalSection31PrintedOddProductExponent31

/-! The fixed-slot half-power identity on a genuinely supported
coefficient of the original Clifford multiplication. Neither the output
exponent nor the scalar read of the even binary factor is a hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k I J : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

theorem printedOddNativeMuHalfSlot31 (l r : List (P.S × ℤ)) (a b z : P.S × ℤ)
    (hz : z ∈ (mu₁ P [a,b]).support)
    (F : MvPolynomial (Option J) k) (e : J → ℤ) :
    koszulSign k (cross true P.g (l ++ ([z] ++ r)) + degree (wt true P.g) l) *
      printedOddHalfSlotValue31 F e ((z.2:k)/2) * (mu₁ P [a,b]) z =
    koszulSign k (cross true P.g (l ++ ([a,b] ++ r)) + origin P.g l) *
      printedOddHalfSlotValue31 F e ((a.2:k)/2 + (b.2:k)/2) *
        (printedOddMuUncrossed31 P a b) z := by
  have hz' : z ∈ (P.odd.repr (P.odd a * P.odd b)).support := by
    change z ∈ (koszulSign k (wt true P.g a) • P.odd.repr (P.odd a * P.odd b)).support at hz
    exact Finsupp.support_smul hz
  have hp : wt true P.g z = degree (wt true P.g) [a,b] + 1 := by
    have h := P.oddFrame.support (Clifford.grade_mul (P.odd_degree a) (P.odd_degree b)) z hz'
    change wt true P.g z + 1 = (wt true P.g a+1) + (wt true P.g b+1) at h
    simp only [degree,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  have hq : z.2 = charge true [a,b] + 2*(0:ℤ) := by
    simpa [charge,step] using printedOddProductExponent31 P a b z hz'
  calc
    _ = koszulSign k (cross true P.g [a,b] +
          (cross true P.g (l ++ ([z] ++ r)) + degree (wt true P.g) l)) *
          printedOddHalfSlotValue31 F e ((z.2:k)/2) *
            (printedOddMuUncrossed31 P a b) z := by
        rw [printedOddMuCross31 P a b,Finsupp.smul_apply,smul_eq_mul]
        simp only [koszulSign_add]
        ring
    _ = _ := by
      simpa only [one_mul,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        Int.cast_zero,add_zero] using
        printedOddHalfSlotPolynomial31 P.g l [a,b] r z 1 0 hp hq F e
          ((printedOddMuUncrossed31 P a b) z)

#print axioms printedOddNativeMuHalfSlot31
end HigherReconstruction.ContactFormal.HKR
