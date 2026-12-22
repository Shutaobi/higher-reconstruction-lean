import HigherReconstruction.HHBarElevLaws
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

open DiagonalDGA DiagonalWeights
namespace Presented
variable {B : DiagonalDGA.Algebra k} {m : List A → Letters k A}
    (E : Presented B g m)
include E

theorem d_weight (i a : A) (h : a ∈ ((-unary m) (Finsupp.single i 1)).support) :
    g a = g i+1 := by
  obtain ⟨x,hx⟩ := E.lift_basis i
  rw [← hx,LinearMap.neg_apply,Finsupp.support_neg,E.diff_code] at h
  simpa only [add_sub_cancel_right] using fiber_iff.mp (E.weights _) a h

theorem mul_weight (i j a : A)
    (h : a ∈ (prod g m (Finsupp.single i 1) (Finsupp.single j 1)).support) :
    g a = g i + g j + 1 := by
  obtain ⟨x,hx⟩ := E.lift_basis i
  obtain ⟨y,hy⟩ := E.lift_basis j
  rw [← hx,← hy,E.prod_code rfl] at h
  exact (fiber_iff.mp (E.weights _) a h).trans (by omega)

theorem differential (i : A) (y : Letters k A) :
    (-unary m) (prod g m (Finsupp.single i 1) y) =
      prod g m ((-unary m) (Finsupp.single i 1)) y +
        koszulSign k (g i+1) • prod g m (Finsupp.single i 1) ((-unary m) y) := by
  obtain ⟨x,hx⟩ := E.lift_basis i
  rw [← hx]
  simp only [LinearMap.neg_apply,E.leibniz,map_neg,smul_neg,neg_add]

/-- RawDG uses the negative unary convention. Its differential is
therefore chosen to be −d, while the resulting suspended operation
is the positive d of the manuscript. -/
def strict (E : Presented B g m) : RawDG k g where
  d := -unary m
  mul := prod g m
  d_grade := E.d_weight
  mul_grade := E.mul_weight
  sq x := by
    simp only [LinearMap.neg_apply,map_neg,neg_neg]
    exact E.sq x
  assoc := E.assoc
  leibniz := E.differential

theorem forms : E.strict.m = m := by
  funext w
  match w with
  | [] => exact E.zero.symm
  | [i] => simp [strict,RawDG.m,unary_single]
  | [i,j] =>
    have h : parityLetter g (Finsupp.single i (1:k)) =
        koszulSign k (g i) • Finsupp.single i 1 :=
      parityLetter_grade g _ _ (fiber_iff.mp (Finsupp.single_mem_supported k _
        (show g i = g i from rfl)))
    change koszulSign k (g i) • taylor m
      (letter (parityLetter g (Finsupp.single i 1)) * letter (Finsupp.single j 1)) = m [i,j]
    rw [h,map_smul,smul_mul_assoc,map_smul,smul_smul,sign_square,one_smul,letter_single,
      letter_single,one_smul,one_smul,← word_append,taylor_word]
    rfl
  | i::j::l::w => exact (E.strict.higher _ (by simp)).trans (E.higher _ (by simp)).symm

theorem bar_square : (insertionBar g m).comp (insertionBar g m) = 0 := by
  have e := E.strict.square
  rw [E.forms] at e
  exact e

end Presented
#print axioms Presented.forms
#print axioms Presented.bar_square
end HigherReconstruction.Characteristic.Unfold
