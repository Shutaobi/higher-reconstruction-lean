import HigherReconstruction.PaperJoins.Sec033ActualPhysicalTwoStatePrismHPeriodBalanced
import HigherReconstruction.PaperJoins.Sec033ActualSparseSectionPeriodBalanced
import HigherReconstruction.PaperJoins.Sec033ActualOriginalQInnerHomotopyKPeriodBalanced
import HigherReconstruction.OddRoofTailQuasi

/-! Remark 3.3: the actual normalized odd/even cochain roof restricts
to the true period-balanced arrays. The old total homotopy identity is
reused; no new Clifford comparison or right inverse is postulated. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic
open HigherReconstruction.Characteristic.DiagonalBar
open Twist
variable {k I T : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

private theorem left_period_general33 (x : A P) (b : E P) (n : ℤ) :
    (d P).mul (Characteristic.Unfold.shift (2*n) x) (atom P b) =
      Characteristic.Unfold.shift (2*n) ((d P).mul x (atom P b)) := by
  induction x using letter_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,LinearMap.add_apply,hx,hy]
  | smul c x hx => simp only [map_smul,LinearMap.smul_apply,hx]
  | basis a =>
    exact actual_odd_mul_period_left33 P a b n

omit [CharZero k] in
private theorem theta_period33 (p n : ℤ) (x : A P) :
    θ (gr P) p (Characteristic.Unfold.shift (2*n) x) =
      Characteristic.Unfold.shift (2*n) (θ (gr P) p x) := by
  induction x using letter_ind with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul c x hx => simp only [map_smul,hx]
  | basis a =>
    change θ (gr P) p (Characteristic.Unfold.shift (2*n) (atom P a)) =
      Characteristic.Unfold.shift (2*n) (θ (gr P) p (atom P a))
    rw [actual_period_shift_atom33,theta_grade _ (atom_grade _ _),
      theta_grade _ (atom_grade _ _),map_smul,actual_period_shift_atom33]
    have e : p*(gr P (a.1,a.2+2*n)+1) =
        p*(gr P a+1) + 2*(p*n) := by
      simp only [gr,wt,step,one_mul]
      ring
    rw [e,sign_even]

omit [CharZero k] [Fintype I] [DecidableEq I] in
private theorem labels_slot33 (i : Bool) (l r : List (T × ℤ)) (a : T × ℤ) :
    labels i (l ++ a::r) =
      labels i l ++ moveLabel (lastState i l) a :: labels (first (lastState i l) a) r := by
  induction l generalizing i with
  | nil => rfl
  | cons b l ih =>
    simp only [List.cons_append,labels,lastState,ih]

omit [CharZero k] [Fintype I] [DecidableEq I] in
private theorem lastState_slot_period33 (i : Bool) (l r : List (T × ℤ)) (b : T) (e n : ℤ) :
    lastState i (l ++ (b,e+2*n)::r) = lastState i (l ++ (b,e)::r) := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append,lastState]
    rw [actual_first_period33 i (b,e) n]
  | cons a l ih => simp only [List.cons_append,lastState,ih]

omit [CharZero k] in
private theorem frame_coefficient_period33 (i : Bool) (l r : List (E P)) (b : P.S) (e n : ℤ) :
    coefficient P i (l ++ (b,e+2*n)::r) = coefficient P i (l ++ (b,e)::r) := by
  induction l generalizing i with
  | nil =>
    simp only [List.nil_append,coefficient]
    rw [actual_first_period33 i (b,e) n,actual_sy_period33 P i (first i (b,e)) (b,e) n]
  | cons a l ih => simp only [List.cons_append,coefficient,ih]

private theorem framed_eval_period33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (i : Bool) (l r : List (E P)) (b : P.S) (e n : ℤ) :
    Twist.eps f (framed P i (l ++ (b,e+2*n)::r)) =
      Characteristic.Unfold.shift (2*n) (Twist.eps f (framed P i (l ++ (b,e)::r))) := by
  rw [framed_eq,framed_eq,map_smul,map_smul,Twist.eps_word,Twist.eps_word,
    frame_coefficient_period33,labels_slot33,labels_slot33,
    actual_first_period33 (lastState i l) (b,e) n,
    actual_moveLabel_period33 (lastState i l) (b,e) n,map_smul]
  have h := periodBalanced_slot33 hf (labels i l)
    (labels (first (lastState i l) (b,e)) r)
    (moveLabel (lastState i l) (b,e)).1 (moveLabel (lastState i l) (b,e)).2 n
  have he : ((moveLabel (lastState i l) (b,e)).1,(moveLabel (lastState i l) (b,e)).2) =
      moveLabel (lastState i l) (b,e) := by cases moveLabel (lastState i l) (b,e); rfl
  rw [he] at h
  rw [h]

private theorem terminal_F_period33 (p : ℤ) (i : Bool) (n : ℤ) (y : A P) :
    F P p i (Characteristic.Unfold.shift (2*n) y) =
      Characteristic.Unfold.shift (2*n) (F P p i y) := by
  rw [F_eq,F_eq]
  change _ • (d P).mul (atom P (P.u,-bit i)) (Characteristic.Unfold.shift (2*n) y) =
    Characteristic.Unfold.shift (2*n) (_ • (d P).mul (atom P (P.u,-bit i)) y)
  rw [actual_odd_mul_period_right33,map_smul]

private theorem periodBalanced_terminal33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    (p : ℤ) (i : Bool) :
    PeriodBalanced33 2 (terminal P p i (Twist.eps f)) := by
  apply periodBalanced_of_slot33
  intro l r b e n
  rw [terminal,terminal,lastState_slot_period33,framed_eval_period33 P hf,
    theta_period33]
  change F P (p+1) i ((d P).mul
      (Characteristic.Unfold.shift (2*n)
        (θ (gr P) 1 (Twist.eps f (framed P i (l ++ (b,e)::r)))))
      (atom P (P.u,bit (lastState i (l ++ (b,e)::r))))) = _
  rw [left_period_general33,terminal_F_period33]

theorem periodBalanced_hom33 {f : Arrays P} (hf : PeriodBalanced33 2 f) (p : ℤ) :
    PeriodBalanced33 2 (hom P p f) := by
  rw [hom_eval]
  exact periodBalanced_smul33 (periodBalanced_add33 (periodBalanced_H33 P hf p false)
    (periodBalanced_H33 P hf p true)) _

/-- No preservation of δ is assumed here. The checked terminal formula
of the old actual glue suffices on its original graded domain. -/
theorem periodBalanced_glue33 {f : Arrays P} (hf : PeriodBalanced33 2 f)
    {p : ℤ} (hg : ArrayGraded (gr P) p f) : PeriodBalanced33 2 (glue P p f) := by
  have e : glue P p f = f - (2:k)⁻¹ •
      ((f-terminal P p false (Twist.eps f)) + (f-terminal P p true (Twist.eps f))) := by
    funext w
    exact glue_formula P hg w
  rw [e]
  exact (periodBalancedSpace33 (k:=k) (T:=P.S) 2).sub_mem hf
    (periodBalanced_smul33
      (periodBalanced_add33
        ((periodBalancedSpace33 (k:=k) (T:=P.S) 2).sub_mem hf (periodBalanced_terminal33 P hf p false))
        ((periodBalancedSpace33 (k:=k) (T:=P.S) 2).sub_mem hf (periodBalanced_terminal33 P hf p true))) _)

theorem periodBalanced_back33 {f : Arrays P} (hf : PeriodBalanced33 1 f)
    {p : ℤ} (hg : f ∈ evenC P p) : PeriodBalanced33 2 (back P p f) := by
  rw [back_eval]
  exact periodBalanced_avg33 (periodBalanced_glue33 P (periodBalanced_sparse33 P hf) (sparse_grade P hg.2))

theorem periodBalanced_fixedH33 {f : Arrays P} (hf : PeriodBalanced33 2 f) (p : ℤ) :
    PeriodBalanced33 2 (fixedH P p f) := by
  rw [fixedH_eval]
  exact periodBalanced_avg33 (periodBalanced_hom33 P hf p)

theorem periodBalanced_totalH33 {f : Arrays P} (hf : PeriodBalanced33 2 f) (p : ℤ) :
    PeriodBalanced33 2 (totalH P p f) := by
  rw [totalH_eval]
  exact periodBalanced_add33 (periodBalanced_K33 P hf)
    (periodBalanced_fixedH33 P (periodBalanced_avg33 hf) p)

/-- The actual odd closed cycle with relative balancing has the same
literal even restriction and the original explicit relative primitive.
The original stage and normalization/actual degree are retained. -/
theorem relative_even_slice_lift33 {p M s : ℤ} {f t g : Arrays P}
    (hf : f ∈ tail P .odd M s p) (hfb : PeriodBalanced33 2 f)
    (hz : dAt P .odd p f = 0)
    (ht : t ∈ tail P .even M s (p-1)) (htb : PeriodBalanced33 1 t)
    (hg : g ∈ tail P .even M s p) (hgb : PeriodBalanced33 1 g)
    (he : dAt P .even (p-1) t = restrict P f - g) :
    back P p g ∈ tail P .odd M s p ∧ PeriodBalanced33 2 (back P p g) ∧
      ∃ h ∈ tail P .odd M s (p-1), PeriodBalanced33 2 h ∧
        dAt P .odd (p-1) h = f - back P p g := by
  refine ⟨tail_include P (tail_back P hg),periodBalanced_back33 P hgb hg.1,
    totalH P p f + back P (p-1) t, (tail P .odd M s (p-1)).add_mem
      (tail_totalH P hf) (tail_include P (tail_back P ht)),
    periodBalanced_add33 (periodBalanced_totalH33 P hfb p) (periodBalanced_back33 P htb ht.1),?_⟩
  change δ (d P) p f = 0 at hz
  change δ (dg₀ P) (p-1) t = restrict P f - g at he
  change δ (d P) (p-1) _ = _
  have h := total_homotopy P hf.1
  rw [hz,map_zero,add_zero] at h
  rw [map_add,h,back_chain P ht.1,sub_add_cancel,he,map_sub]
  abel

#print axioms periodBalanced_glue33
#print axioms periodBalanced_back33
#print axioms periodBalanced_totalH33
#print axioms relative_even_slice_lift33
end HigherReconstruction.OddRoof.Taylor.Prism
