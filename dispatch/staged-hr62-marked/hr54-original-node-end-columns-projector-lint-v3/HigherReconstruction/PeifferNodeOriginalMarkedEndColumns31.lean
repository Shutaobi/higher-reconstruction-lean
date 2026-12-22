import HigherReconstruction.PeifferNodeOperators
import HigherReconstruction.PeifferNodeIdeal

/-! Actual values of the four original marked endomorphisms on
 the original global generators of the same Peiffer node. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u
variable (k : Type u) [Field k]

inductive LiteralNodeOriginalMark31
  | e | z | a | b

section OriginalFreeProjection
variable {S : Type u} [CommRing S] [Algebra k S]
  (r : Reflection k S) [NeZero (2:k)]
attribute [local instance] Reflection.ownAlgebra

private def literalNodeOriginalFreeProjector31 : r.E := r.words.e

omit [NeZero (2:k)] in
private theorem literalNodeOriginalFreeProjector_apply31 (p : r.V) :
    literalNodeOriginalFreeProjector31 k r p = (p.1,0) := rfl
end OriginalFreeProjection

def literalNodeOriginalMarkedOp31 [NeZero (2:k)] :
    LiteralNodeOriginalMark31 → (reflection k).E
  | .e => literalNodeOriginalFreeProjector31 k (reflection k)
  | .z => (reflection k).z
  | .a => (reflection k).j (reflection k).a
  | .b => (reflection k).j (reflection k).b

theorem literalNodeOriginalDiagonalMarks31 [NeZero (2:k)] (p : (reflection k).V) :
    literalNodeOriginalMarkedOp31 k .e p = (p.1,0) ∧
    literalNodeOriginalMarkedOp31 k .z p = (p.1,-p.2) := by
  refine ⟨literalNodeOriginalFreeProjector_apply31 k (reflection k) p,?_⟩
  let r := reflection k
  change r.z p = (p.1,-p.2)
  apply r.split.injective
  exact (r.z_apply p).trans ((r.split_reflect p).trans
    ((sub_eq_add_neg p.1.val p.2.val).trans (r.split_apply (p.1,-p.2)).symm))

theorem literalNodeOriginalAColumns31 [NeZero (2:k)] :
    literalNodeOriginalMarkedOp31 k .a (1,0) = (0,(reflection k).A) ∧
    literalNodeOriginalMarkedOp31 k .a (0,(reflection k).A) = ((reflection k).u,0) ∧
    literalNodeOriginalMarkedOp31 k .a (0,(reflection k).B) = ((reflection k).w,0) := by
  let r := reflection k
  change r.j r.a (1,0) = (0,r.A) ∧ r.j r.a (0,r.A) = (r.u,0) ∧ r.j r.a (0,r.B) = (r.w,0)
  refine ⟨?_,?_,?_⟩
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.a * (1+0) = 0+r.a
    simp
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.a * (0+r.a) = r.a*r.a+0
    simp
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.a * (0+r.b) = r.a*r.b+0
    simp

theorem literalNodeOriginalBColumns31 [NeZero (2:k)] :
    literalNodeOriginalMarkedOp31 k .b (1,0) = (0,(reflection k).B) ∧
    literalNodeOriginalMarkedOp31 k .b (0,(reflection k).A) = ((reflection k).w,0) ∧
    literalNodeOriginalMarkedOp31 k .b (0,(reflection k).B) = ((reflection k).v,0) := by
  let r := reflection k
  change r.j r.b (1,0) = (0,r.B) ∧ r.j r.b (0,r.A) = (r.w,0) ∧ r.j r.b (0,r.B) = (r.v,0)
  refine ⟨?_,?_,?_⟩
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.b * (1+0) = 0+r.b
    simp
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.b * (0+r.a) = r.a*r.b+0
    rw [zero_add,add_zero,mul_comm]
  · apply r.split.injective
    rw [r.j_apply,r.split_apply,r.split_apply]
    change r.b * (0+r.b) = r.b*r.b+0
    simp

#print axioms literalNodeOriginalDiagonalMarks31
#print axioms literalNodeOriginalAColumns31
#print axioms literalNodeOriginalBColumns31
end HigherReconstruction.ResidueDual.Node.Cech
end
