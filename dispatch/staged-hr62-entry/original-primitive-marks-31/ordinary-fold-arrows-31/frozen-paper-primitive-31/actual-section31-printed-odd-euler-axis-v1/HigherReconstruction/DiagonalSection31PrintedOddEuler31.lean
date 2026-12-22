import HigherReconstruction.ContactHKREulerCocycle
import HigherReconstruction.ContactOddLaurentRestriction

/-! The arity-one Laurent axis in the literal half-exponent formula
of the frozen Proposition 3.1 proof. Here the odd exponent is a label
of the existing Clifford algebra, not a new choice of a square root.
The result reads the actual normalized restriction and its small
Laurent edge. It is not an assertion about higher Taylor coefficients. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap HigherReconstruction.BarDesuspension
open Finsupp

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def printedOddEulerArray31 : Co k (P.S × ℤ)
  | [z] => Finsupp.single z ((z.2:k)/2)
  | _ => 0

theorem printedOddEulerSupportedAt31 (w : List (P.S × ℤ)) (z : P.S × ℤ)
    (hz : z ∈ (printedOddEulerArray31 P w).support) : w = [z] := by
  match w with
  | [] | _::_::_ => simp [printedOddEulerArray31] at hz
  | [a] =>
    have e : z = a := by
      by_contra ne
      exact Finsupp.mem_support_iff.mp hz (Finsupp.single_eq_of_ne ne)
    subst z
    rfl

theorem printedOddEulerNormal31 : norm (P.u,0) (printedOddEulerArray31 P) := by
  intro w h
  match w with
  | [] | _::_::_ => rfl
  | [a] =>
    have e : a = (P.u,0) := (List.mem_singleton.mp h).symm
    subst a
    simp [printedOddEulerArray31]

theorem printedOddEulerGrade31 :
    HigherReconstruction.Characteristic.ArrayGraded (wt true P.g) 0
      (printedOddEulerArray31 P) := by
  intro w a ha
  rw [printedOddEulerSupportedAt31 P w a ha]
  simp [HigherReconstruction.BarTriangular.degree]

theorem printedOddEulerFixed31 : Fixed (printedOddEulerArray31 P) := by
  apply fixed_of_parity
  intro w a ha
  rw [printedOddEulerSupportedAt31 P w a ha]
  simp [chargeQ,HigherReconstruction.BarTriangular.degree]

variable [CharZero k]

theorem printedOddEulerRestricts31 :
    restrict P (printedOddEulerArray31 P) = eulerArray P := by
  funext w
  apply Finsupp.ext
  intro a
  rw [restrict_coefficient P (printedOddEulerFixed31 P)]
  match w with
  | [] | _::_::_ => rfl
  | [b] =>
    change (Finsupp.single (twice b) (((twice b).2 : k)/2)) (twice a) =
      (Finsupp.single b (b.2:k)) a
    have e : (((twice b).2:k)/2) = (b.2:k) := by
      simp only [twice,Int.cast_mul,Int.cast_ofNat]
      field_simp
    rw [e]
    simpa only [push_single,zeroQ,sign_zero,mul_one] using
      (push_double (Finsupp.single b (b.2:k)) a)

theorem printedOddEulerSmallEdge31 :
    OddLaurent.edgeRestriction (k:=k) 0
        (printedOddEulerArray31 P [(P.u,1)] (P.u,1)) =
      eulerArray P [(P.u,1)] (P.u,1) := by
  rw [OddLaurent.edge_even (k:=k) 0 (by decide : Even (0:ℤ))]
  simp [printedOddEulerArray31,eulerArray]

#print axioms printedOddEulerGrade31
#print axioms printedOddEulerNormal31
#print axioms printedOddEulerFixed31
#print axioms printedOddEulerRestricts31
#print axioms printedOddEulerSmallEdge31
end HigherReconstruction.ContactFormal.HKR
