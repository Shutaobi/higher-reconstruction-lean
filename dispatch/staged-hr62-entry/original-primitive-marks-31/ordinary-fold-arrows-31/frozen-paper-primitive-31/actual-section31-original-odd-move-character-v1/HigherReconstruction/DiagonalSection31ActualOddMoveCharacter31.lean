import HigherReconstruction.DiagonalSection31ActualOddShiftDownstairs31
import HigherReconstruction.OddRoofDilate

/-! Literal odd analogue of `move_letters`: the exponent belongs to the
old q-label, not to the even Laurent degree. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof (place place_single finiteLinear finite_degree)
variable {k I J : Type*} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [CharZero k]

def oddDilation31 {A : Type*} (g : A → ℤ) (n : ℤ) (c : kˣ) : Module.End k (Letters k A) :=
  Finsupp.linearCombination k (fun b => Finsupp.single b (c^(n-g b)).val)

theorem oddDilationAt31 {A : Type*} (g : A → ℤ) (n : ℤ) (c : kˣ) (x : Letters k A) (b : A) :
    oddDilation31 g n c x b = (c^(n-g b)).val * x b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp [oddDilation31]
  | add u v hu hv => rw [map_add,Finsupp.add_apply,hu,hv,Finsupp.add_apply,mul_add]
  | single a r =>
    simp only [oddDilation31,Finsupp.linearCombination_single,Finsupp.smul_single,
      smul_eq_mul,Finsupp.single_apply]
    split
    · subst b; exact mul_comm _ _
    · rw [mul_zero]

theorem actualOddMoveDilation31 {A : Type*} (g : A → ℤ) (n j : ℤ) (c : kˣ) (x : Letters k A)
    (h : ∀ b ∈ x.support, n-g b = j) :
    move true g n (oddDilation31 g n c x) = (c^j).val • place j x := by
  classical
  have hc : oddDilation31 g n c x = (c^j).val • x := by
    ext b
    rw [oddDilationAt31,Finsupp.smul_apply,smul_eq_mul]
    by_cases hb : b ∈ x.support
    · rw [h b hb]
    · rw [Finsupp.notMem_support_iff.mp hb,mul_zero,mul_zero]
  have he : move true g n x = place j x := by
    conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum]
    conv_rhs => rw [← Finsupp.sum_single x,map_finsuppSum]
    apply Finsupp.sum_congr
    intro b hb
    rw [move_single,place_single,step,Int.ediv_one,h b hb]
  rw [hc,map_smul,he]

theorem actualOddMoveLetters31
    (L : Unary.Strict (oddWeights k I) (oddWeights k J)) (P : Palette k I) (R : Palette k J)
    (n : ℤ) (x : Letters k P.S) :
    up L P R (move true P.g n x) =
      move true R.g n (oddDilation31 R.g n (lambda L) (finiteLinear (downstairs L) P R x)) := by
  have h (a : P.S) :
      up L P R (move true P.g n (Finsupp.single a 1)) =
        move true R.g n (oddDilation31 R.g n (lambda L)
          (finiteLinear (downstairs L) P R (Finsupp.single a 1))) := by
    rw [move_single,step,Int.ediv_one,← place_single,actualOddShiftDownstairs31,
      actualOddMoveDilation31 R.g n (n-P.g a)]
    intro b hb
    rw [finite_degree (downstairs L) P R a b hb]
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add,map_add]
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,h,map_smul,map_smul,map_smul]

#print axioms oddDilationAt31
#print axioms actualOddMoveDilation31
#print axioms actualOddMoveLetters31
end HigherReconstruction.OddRoof.Taylor.Prism.LinearRoof
