import D5ActualCentralMcKayD5AmbientDuValMonicUZStep
import D5ActualCentralMcKayD5AmbientDuValMonicFiniteCuts

/-! Actual u-plus-z filtration growth of the feedback terms and
preservation on the two families in the finite monic telescope. -/
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
universe u
variable (K : Type u) [Field K]
local notation "P" => Chart.Ring3 K

theorem originalD5AmbientDuValMonicIter_UZBelowZero (f : P) (n : ℕ) :
    originalD5AmbientUZBelowZero K n (originalD5AmbientDuValMonicIter K f n) := by
  induction n with
  | zero =>
    intro e he
    exact (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    exact originalD5AmbientDuValMonicStep_UZBelowZero_succ K n _ ih

theorem originalD5AmbientDuValRemainderFamily_UZBelowZero (f : P) (n : ℕ) :
    originalD5AmbientUZBelowZero K n
      (originalD5AmbientXLinearPart K (originalD5AmbientDuValMonicIter K f n)) :=
  originalD5AmbientXLinearPart_UZBelowZero K n _
    (originalD5AmbientDuValMonicIter_UZBelowZero K f n)

theorem originalD5AmbientDuValQuotientFamily_UZBelowZero (f : P) (n : ℕ) :
    originalD5AmbientUZBelowZero K n
      (originalD5AmbientXShiftTwo K (originalD5AmbientDuValMonicIter K f n)) :=
  originalD5AmbientUZBelowZero_shiftTwo K n _
    (originalD5AmbientDuValMonicIter_UZBelowZero K f n)

#print axioms originalD5AmbientDuValMonicIter_UZBelowZero
#print axioms originalD5AmbientDuValRemainderFamily_UZBelowZero
#print axioms originalD5AmbientDuValQuotientFamily_UZBelowZero
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
