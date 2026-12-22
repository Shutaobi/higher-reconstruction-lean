import HigherReconstruction.DiagonalSection31PrintedOddSlotPolynomial31

/-! The actual suspended odd ground word at a chosen ordered cut keeps
every unchanged half argument, and the inserted argument is precisely its
block's sum plus the original inner Laurent offset. The final output
exponent uses the sum of the original two offsets. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
variable {k : Type*} {S : Type*} [Field k] [CharZero k]

omit [CharZero k] in
theorem printedCFOddCutOutputPeriod31 (l m r : List (S × ℤ)) (y : S × ℤ) (c : ℤ) :
    let z : S × ℤ := (y.1,2*y.2+charge true m)
    2*(c+y.2)+charge true (l ++ (m ++ r)) =
      2*c+charge true (l ++ z::r) := by
  intro z
  have hc : charge true (z::r) = z.2 + charge true r := by simp [charge,step]
  simp only [charge_append,hc]
  dsimp only [z]
  ring

theorem printedCFOddCutHalfArgumentList31 (l m r : List (S × ℤ)) (y : S × ℤ) :
    let z : S × ℤ := (y.1,2*y.2+charge true m)
    (l ++ z::r).map (fun x => (x.2:k)/2) =
      l.map (fun x => (x.2:k)/2) ++
        (((m.map (fun x => (x.2:k)/2)).sum + (y.2:k)) :: r.map (fun x => (x.2:k)/2)) := by
  intro z
  have hz : z.2 = charge true m + 2*y.2 := by
    change 2*y.2 + charge true m = _
    exact add_comm _ _
  simp only [List.map_append,List.map_cons,printedOddHalfSlotArgument31 (k:=k) m z y.2 hz]

#print axioms printedCFOddCutOutputPeriod31
#print axioms printedCFOddCutHalfArgumentList31
end HigherReconstruction.Characteristic.Unfold
