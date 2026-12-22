import HigherReconstruction.PeifferNodeBracket
import HigherReconstruction.PeifferNodeBeta

/-! # The two actions on the balanced coefficient and its transverse functional -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node
universe u
variable {k S Λ : Type u} [Field k] [CommRing S] [Algebra k S] [Ring Λ] [Algebra k Λ]
open scoped TensorProduct

namespace Auslander
variable {r : Reflection k S} {W : IdempotentWords k Λ} (Y : Auslander W r)
variable [NeZero (2:k)]
open Reflection

omit [NeZero (2:k)] in
theorem left_br (c x y : S) :
    W.fragment.lbar (Y.j c) (Y.br x y) = Y.br (c*x) y := by
  change W.π (W.l (Y.j c) (W.word (Y.j x) (Y.j y))) = W.π (W.word (Y.j (c*x)) (Y.j y))
  rw [W.l_word,map_mul]

omit [NeZero (2:k)] in
theorem right_br (c x y : S) :
    W.fragment.rbar (Y.j c) (Y.br x y) = Y.br x (c*y) := by
  change W.π (W.r (Y.j c) (W.word (Y.j x) (Y.j y))) = W.π (W.word (Y.j x) (Y.j (c*y)))
  rw [W.r_word,mul_comm c y,map_mul]

variable (P : r.Axes)

theorem β_left (c : r.base) (z : W.D) :
    Y.β P (W.fragment.lbar (Y.j c.val) z) = r.eval c.val*Y.β P z := by
  refine Y.span (fun u => Y.β P (W.fragment.lbar (Y.j c.val) u) = r.eval c.val*Y.β P u)
    (by simp) ?_ ?_ z
  · intro x y
    rw [Y.left_br,br,br,Y.β_apply,Y.β_apply,jet_fixed P c]
    exact mul_assoc _ _ _
  · intro x y h g
    rw [map_add,map_add,h,g,map_add,mul_add]

theorem β_right (c : r.base) (z : W.D) :
    Y.β P (W.fragment.rbar (Y.j c.val) z) = Y.β P z*r.eval c.val := by
  refine Y.span (fun u => Y.β P (W.fragment.rbar (Y.j c.val) u) = Y.β P u*r.eval c.val)
    (by simp) ?_ ?_ z
  · intro x y
    rw [Y.right_br,br,br,Y.β_apply,Y.β_apply,jet_fixed P c]
    change (jet P x).1*(r.eval c.val*(jet P y).2)=_
    rw [mul_comm (r.eval c.val),mul_assoc]
  · intro x y h g
    rw [map_add,map_add,h,g,map_add,add_mul]

#print axioms β_left
#print axioms β_right
end Auslander
end HigherReconstruction.ResidueDual.Node
