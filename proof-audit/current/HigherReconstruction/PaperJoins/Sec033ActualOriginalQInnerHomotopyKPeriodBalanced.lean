import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction
import HigherReconstruction.PaperJoins.Sec033ActualCliffordProductAndFramePeriodTranslation
import HigherReconstruction.OddRoofInner

/-! Remark 3.3: the actual original K homotopy (q insertion, q⁻¹ on the
left) preserves strict relative central period balancing. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open Twist
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1000000

/-- Exact evaluation of the existing q insertion after a prefix. -/
def qPrismPrefix33 (f : Arrays P) (v w : List (E P)) : A P :=
  Twist.eps f (word v * (innerUnit P).T (word w))

private theorem qPrismPrefix_nil33 (f : Arrays P) (v : List (E P)) :
    qPrismPrefix33 P f v [] = f (v ++ [(P.u,1)]) := by
  rw [qPrismPrefix33,word_nil]
  change Twist.eps f (word v * put chargeQ 1 (qLetter P) 1) = _
  rw [put_one]
  change Twist.eps f (word v * basis P (P.u,1)) = _
  rw [basis_eq,← word_append,Twist.eps_word]

private theorem qPrismPrefix_cons33 (f : Arrays P) (v : List (E P)) (a : E P)
    (w : List (E P)) :
    qPrismPrefix33 P f v (a::w) =
      f (v ++ (P.u,1)::a::w) +
      koszulSign k a.2 • qPrismPrefix33 P f (v++[a]) w := by
  have hleft : word (k:=k) v * (letter (qLetter P) * word (a::w)) =
      word (v ++ (P.u,1)::a::w) := by
    change word v * (basis P (P.u,1)*word (a::w)) = _
    rw [← basis_cons,← word_append]
  rw [qPrismPrefix33]
  change Twist.eps f (word v * put chargeQ 1 (qLetter P) (word (a::w))) = _
  rw [put_cons,mul_add,map_add,hleft,Twist.eps_word]
  simp only [one_mul,chargeQ]
  rw [mul_smul_comm,map_smul,← mul_assoc,← word_append]
  rfl

private theorem qPrismPrefix_preserves_left33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (w l r : List (E P)) (b : P.S) (e n : ℤ) :
    qPrismPrefix33 P f (l ++ (b,e+2*n)::r) w =
      Characteristic.Unfold.shift (2*n) (qPrismPrefix33 P f (l ++ (b,e)::r) w) := by
  induction w generalizing l r with
  | nil =>
    rw [qPrismPrefix_nil33,qPrismPrefix_nil33]
    simpa only [List.append_assoc,List.cons_append] using
      periodBalanced_slot33 hf l (r ++ [(P.u,1)]) b e n
  | cons a w ih =>
    rw [qPrismPrefix_cons33,qPrismPrefix_cons33,map_add,map_smul]
    have h := periodBalanced_slot33 hf l (r ++ (P.u,1)::a::w) b e n
    have t := ih l (r ++ [a])
    simpa only [List.append_assoc,List.cons_append] using
      congrArg₂ (fun x y : A P => x+y) h (congrArg (fun x : A P => koszulSign k a.2 • x) t)

private theorem qPrismPrefix_preserves_word33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (v l r : List (E P)) (b : P.S) (e n : ℤ) :
    qPrismPrefix33 P f v (l ++ (b,e+2*n)::r) =
      Characteristic.Unfold.shift (2*n) (qPrismPrefix33 P f v (l ++ (b,e)::r)) := by
  induction l generalizing v with
  | nil =>
    simp only [List.nil_append]
    rw [qPrismPrefix_cons33,qPrismPrefix_cons33,map_add,map_smul]
    change _ + koszulSign k (e+2*n) • _ = _ + koszulSign k e • _
    rw [sign_even]
    have h := periodBalanced_slot33 hf (v ++ [(P.u,1)]) r b e n
    have t := qPrismPrefix_preserves_left33 P hf r v [] b e n
    simpa only [List.append_assoc,List.cons_append, List.append_nil] using
      congrArg₂ (fun x y : A P => x+y) h (congrArg (fun x : A P => koszulSign k e • x) t)
  | cons a l ih =>
    simp only [List.cons_append]
    rw [qPrismPrefix_cons33,qPrismPrefix_cons33,map_add,map_smul]
    have h := periodBalanced_slot33 hf (v ++ [(P.u,1),a] ++ l) r b e n
    have t := ih (v ++ [a])
    simpa only [List.append_assoc,List.cons_append,List.singleton_append] using
      congrArg₂ (fun x y : A P => x+y) h (congrArg (fun x : A P => koszulSign k a.2 • x) t)

private theorem periodBalanced_qHomotopy33 {f : Arrays P} (hf : PeriodBalanced33 2 f) :
    PeriodBalanced33 2 ((innerUnit P).H f) := by
  apply periodBalanced_of_slot33
  intro l r b e n
  have h (w : List (E P)) : (innerUnit P).H f w =
      (d P).mul (atom P (P.u,-1)) (qPrismPrefix33 P f [] w) := by
    rw [Twist.UnitTwist.H_eval,qPrismPrefix33,word_nil,one_mul]
    rfl
  rw [h,h,qPrismPrefix_preserves_word33 P hf,actual_odd_mul_period_right33]

theorem periodBalanced_K33 {f : Arrays P} (hf : PeriodBalanced33 2 f) :
    PeriodBalanced33 2 (K P f) := by
  rw [K,LinearMap.smul_apply]
  exact periodBalanced_smul33 (periodBalanced_qHomotopy33 P hf) _

#print axioms periodBalanced_K33
end HigherReconstruction.OddRoof.Taylor.Prism
