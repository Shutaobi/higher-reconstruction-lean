import HigherReconstruction.PaperJoins.Sec033ActualPeriodBalancedArrayReynoldsRestriction
import HigherReconstruction.PaperJoins.Sec033ActualCliffordProductAndFramePeriodTranslation
import HigherReconstruction.OddRoofPathSupport

/-! Remark 3.3: preserve the full relative-period balancing through the
same physical two-state prism H. The actual U and F are unchanged. -/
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
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

/-- Evaluate the original physical U prism under an arbitrary true
transformed prefix. This is the same U on the original tensor word. -/
def periodPrismPrefix33 (f : Arrays P) (v : List (E P)) (i : Bool)
    (w : List (E P)) : A P :=
  Twist.eps f (word v * U P i (word w))

private theorem periodPrismPrefix_nil33 (f : Arrays P) (v : List (E P)) (i : Bool) :
    periodPrismPrefix33 P f v i [] = f (v ++ [(P.u,bit i)]) := by
  rw [periodPrismPrefix33,word_nil,U_one]
  change Twist.eps f (word v * basis P (P.u,bit i)) = _
  rw [basis_eq,← word_append,Twist.eps_word]

private theorem periodPrismPrefix_cons33 (f : Arrays P) (v : List (E P)) (i : Bool)
    (a : E P) (w : List (E P)) :
    periodPrismPrefix33 P f v i (a::w) =
      f (v ++ (P.u,bit i)::a::w) +
      sy P i (first i a) a • periodPrismPrefix33 P f (v ++ [moveLabel i a]) (first i a) w := by
  have hleft : word (k:=k) v * (letter (q P i) * word (a::w)) =
      word (v ++ (P.u,bit i)::a::w) := by
    change word v * (basis P (P.u,bit i)*word (a::w)) = _
    rw [← basis_cons,← word_append]
  rw [periodPrismPrefix33,U_cons,mul_add,map_add,hleft,Twist.eps_word,Y_atom,map_smul,
    smul_mul_assoc,mul_smul_comm,map_smul,← mul_assoc]
  change _ + _ • Twist.eps f
      (word v * basis P (moveLabel i a) * U P (first i a) (word w)) = _
  rw [basis_eq,← word_append]
  rfl

/-- A central period can move out of any slot in the already rewritten
prefix of the actual prism. -/
theorem periodPrismPrefix_preserves_left33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (w l r : List (E P)) (i : Bool) (b : P.S) (e n : ℤ) :
    periodPrismPrefix33 P f (l ++ (b,e+2*n)::r) i w =
      Characteristic.Unfold.shift (2*n) (periodPrismPrefix33 P f (l ++ (b,e)::r) i w) := by
  induction w generalizing l r i with
  | nil =>
    rw [periodPrismPrefix_nil33,periodPrismPrefix_nil33]
    simpa only [List.append_assoc,List.cons_append] using
      periodBalanced_slot33 hf l (r ++ [(P.u,bit i)]) b e n
  | cons a w ih =>
    rw [periodPrismPrefix_cons33,periodPrismPrefix_cons33,map_add,map_smul]
    have h := periodBalanced_slot33 hf l (r ++ (P.u,bit i)::a::w) b e n
    have t := ih l (r ++ [moveLabel i a]) (first i a)
    simpa only [List.append_assoc,List.cons_append] using
      congrArg₂ (fun x y : A P => x+y) h (congrArg (fun x : A P => sy P i (first i a) a • x) t)

/-- A central period can move out of any remaining input of the same
physical prism, including the input where the two-state frame changes. -/
theorem periodPrismPrefix_preserves_word33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (v l r : List (E P)) (i : Bool) (b : P.S) (e n : ℤ) :
    periodPrismPrefix33 P f v i (l ++ (b,e+2*n)::r) =
      Characteristic.Unfold.shift (2*n) (periodPrismPrefix33 P f v i (l ++ (b,e)::r)) := by
  induction l generalizing v i with
  | nil =>
    simp only [List.nil_append]
    rw [periodPrismPrefix_cons33,periodPrismPrefix_cons33,map_add,map_smul,
      actual_first_period33 i (b,e) n,
      actual_sy_period33 P i (first i (b,e)) (b,e) n,
      actual_moveLabel_period33 i (b,e) n]
    have h := periodBalanced_slot33 hf (v ++ [(P.u,bit i)]) r b e n
    have t := periodPrismPrefix_preserves_left33 P hf r v [] (first i (b,e))
      (moveLabel i (b,e)).1 (moveLabel i (b,e)).2 n
    simpa only [List.append_assoc,List.cons_append,Prod.mk.eta] using
      congrArg₂ (fun x y : A P => x+y) h
        (congrArg (fun x : A P => sy P i (first i (b,e)) (b,e) • x) t)
  | cons a l ih =>
    simp only [List.cons_append]
    rw [periodPrismPrefix_cons33,periodPrismPrefix_cons33,map_add,map_smul]
    have h := periodBalanced_slot33 hf (v ++ [(P.u,bit i),a] ++ l) r b e n
    have t := ih (v ++ [moveLabel i a]) (first i a)
    simpa only [List.append_assoc,List.cons_append,List.singleton_append] using
      congrArg₂ (fun x y : A P => x+y) h
        (congrArg (fun x : A P => sy P i (first i a) a • x) t)

private theorem actual_F_period33 (p : ℤ) (i : Bool) (n : ℤ) (y : A P) :
    F P p i (Characteristic.Unfold.shift (2*n) y) =
      Characteristic.Unfold.shift (2*n) (F P p i y) := by
  rw [F_eq,F_eq]
  change _ • (d P).mul (atom P (P.u,-bit i)) (Characteristic.Unfold.shift (2*n) y) =
    Characteristic.Unfold.shift (2*n) (_ • (d P).mul (atom P (P.u,-bit i)) y)
  rw [actual_odd_mul_period_right33,map_smul]

/-- The actual existing degree-lowering H preserves k[u±]-relative
cochains, with every original integral q power and all Laurent signs. -/
theorem periodBalanced_H33 {f : Arrays P} (hf : PeriodBalanced33 2 f) (p : ℤ) (i : Bool) :
    PeriodBalanced33 2 (H P p i f) := by
  apply periodBalanced_of_slot33
  intro l r b e n
  have h (w : List (E P)) : H P p i f w = F P p i (periodPrismPrefix33 P f [] i w) := by
    rw [H_eval,periodPrismPrefix33,word_nil,one_mul]
  rw [h,h,periodPrismPrefix_preserves_word33 P hf,actual_F_period33]

#print axioms periodPrismPrefix_preserves_left33
#print axioms periodPrismPrefix_preserves_word33
#print axioms periodBalanced_H33
end HigherReconstruction.OddRoof.Taylor.Prism
