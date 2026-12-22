import HigherReconstruction.DiagonalSection31PrintedOddSlotSign31
import Mathlib.Algebra.MvPolynomial.Funext

/-! The singled-out argument to the *given* exponent polynomial is
read either on the result of the literal inner operation or on its
whole contiguous block. Combining with the existing suspended crossing
gives a term identity, not an assumed agreement on an even lattice. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
variable {k A J : Type*} [Field k]

theorem printedOddHalfCharge31 (b : List (A × ℤ)) :
    (charge true b:k)/2 = (b.map (fun x => (x.2:k)/2)).sum := by
  induction b with
  | nil => simp [charge]
  | cons a b ih =>
    have e : charge true (a::b) = a.2 + charge true b := by simp [charge,step]
    change (charge true (a::b):k)/2 = (a.2:k)/2 + (b.map (fun x => (x.2:k)/2)).sum
    rw [e,Int.cast_add,add_div,ih]

variable [CharZero k]

theorem printedOddHalfSlotArgument31 (b : List (A × ℤ)) (z : A × ℤ) (c : ℤ)
    (hq : z.2 = charge true b + 2*c) :
    (z.2:k)/2 = (b.map (fun x => (x.2:k)/2)).sum + (c:k) := by
  rw [hq,← printedOddHalfCharge31 (k:=k) b]
  push_cast
  ring

omit [CharZero k] in
def printedOddHalfSlotValue31 (F : MvPolynomial (Option J) k) (e : J → ℤ) (t : k) : k :=
  MvPolynomial.eval (fun i => match i with
    | none => t
    | some j => (e j:k)/2) F

theorem printedOddHalfSlotPolynomial31 (g : A → ℤ) (l b r : List (A × ℤ))
    (z : A × ℤ) (p c : ℤ)
    (hp : wt true g z = degree (wt true g) b + p)
    (hq : z.2 = charge true b + 2*c)
    (F : MvPolynomial (Option J) k) (e : J → ℤ) (x : k) :
    koszulSign k (cross true g b +
      (cross true g (l ++ ([z] ++ r)) + p*degree (wt true g) l)) *
      printedOddHalfSlotValue31 F e ((z.2:k)/2) * x =
    koszulSign k (cross true g (l ++ (b ++ r)) + p*origin g l) *
      printedOddHalfSlotValue31 F e ((b.map (fun a => (a.2:k)/2)).sum + (c:k)) * x := by
  rw [printedOddSlotSign31 g l b r z p c hp hq,
    printedOddHalfSlotArgument31 (k:=k) b z c hq]

#print axioms printedOddHalfCharge31
#print axioms printedOddHalfSlotArgument31
#print axioms printedOddHalfSlotPolynomial31
end HigherReconstruction.Characteristic.Unfold
