import HigherReconstruction.PeifferNodeAtlas
import HigherReconstruction.PeifferNodeCechFormal

/-! The original two blow-up chart frames. On the right chart the
chosen O(1) section W is T times the left section U, with T=W/U
in the exact original overlap. WPart j is therefore the image of
the untwisted WPart under this very power of the transition.
Keep the same two charts, same completion, and same Čech map. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open scoped TensorProduct
universe u
variable (k : Type u) [Field k]

/-- Integral power of the original ratio T in the Laurent overlap. -/
def literalNodeRatioShift31 (j : ℤ) : Laurent k := mon k (0,0,j)

theorem literalNodeRatioShift_zero31 : literalNodeRatioShift31 k 0 = 1 :=
  mon_zero k

theorem literalNodeRatioShift_one31 : literalNodeRatioShift31 k 1 = T k := rfl

theorem literalNodeRatioShift_negOne31 : literalNodeRatioShift31 k (-1) = J k := rfl

theorem literalNodeRatioShift_mul31 (j l : ℤ) :
    literalNodeRatioShift31 k j * literalNodeRatioShift31 k l =
      literalNodeRatioShift31 k (j+l) :=
  mon_add k (0,0,j) (0,0,l)

theorem literalNodeRatioShift_unit31 (j : ℤ) : IsUnit (literalNodeRatioShift31 k j) := by
  refine ⟨⟨literalNodeRatioShift31 k j, literalNodeRatioShift31 k (-j), ?_, ?_⟩, rfl⟩
  · rw [literalNodeRatioShift_mul31, add_neg_cancel, literalNodeRatioShift_zero31]
  · rw [literalNodeRatioShift_mul31, neg_add_cancel, literalNodeRatioShift_zero31]

/-- Multiplication by the literal ratio, linear over the original cone. -/
def literalNodeRatioMul31 (j : ℤ) : Laurent k →ₗ[cone k] Laurent k where
  toFun x := literalNodeRatioShift31 k j * x
  map_add' x y := mul_add _ _ _
  map_smul' c x := by
    change literalNodeRatioShift31 k j * (c.val*x) = c.val * (literalNodeRatioShift31 k j*x)
    ac_rfl

theorem literalNodeRatioMul_memW31 (j l : ℤ) {x : Laurent k}
    (hx : x ∈ WPart k l) : literalNodeRatioMul31 k j x ∈ WPart k (l+j) := by
  classical
  change mul k (literalNodeRatioShift31 k j) x ∈ R k (l+j)
  rw [mul_sum]
  refine Submodule.sum_mem _ (fun p hp => Submodule.sum_mem _ (fun q hq => ?_))
  obtain ⟨rfl,_⟩ := (Finsupp.mem_support_single p (0,0,j) (1:k)).mp hp
  have h : q.2.2 ≤ 2*(q.2.1:ℤ)+l :=
    (Finsupp.mem_supported k _).mp (show (x : Weight →₀ k) ∈ R k l from hx) hq
  apply Finsupp.single_mem_supported
  change j+q.2.2 ≤ 2*((0+q.2.1:ℕ):ℤ)+(l+j)
  omega

private theorem literalNodeRatioMul_cancel31 (j l : ℤ) (x : Laurent k) (h : j+l=0) :
    literalNodeRatioMul31 k j (literalNodeRatioMul31 k l x) = x := by
  change literalNodeRatioShift31 k j * (literalNodeRatioShift31 k l * x) = x
  rw [← mul_assoc, literalNodeRatioShift_mul31, h, literalNodeRatioShift_zero31, one_mul]

theorem literalNodeUPart_is_chart31 (x : Laurent k) :
    x ∈ UPart k ↔ x ∈ chartU k := Iff.rfl

theorem literalNodeWPart_zero_is_chart31 (x : Laurent k) :
    x ∈ WPart k 0 ↔ x ∈ chartW k := Iff.rfl

/-- O(j) on the right original affine open is still a free
one-generator module. Its image in the fixed left frame on the
overlap is multiplication by the original T^j. -/
def literalNodeWFrame31 (j : ℤ) : WPart k 0 ≃ₗ[cone k] WPart k j where
  toFun x := ⟨literalNodeRatioMul31 k j x.val, by
    simpa only [zero_add] using literalNodeRatioMul_memW31 k j 0 x.property⟩
  invFun y := ⟨literalNodeRatioMul31 k (-j) y.val, by
    simpa only [add_neg_cancel] using literalNodeRatioMul_memW31 k (-j) j y.property⟩
  left_inv x := Subtype.ext (literalNodeRatioMul_cancel31 k (-j) j x.val (neg_add_cancel j))
  right_inv y := Subtype.ext (literalNodeRatioMul_cancel31 k j (-j) y.val (add_neg_cancel j))
  map_add' x y := Subtype.ext ((literalNodeRatioMul31 k j).map_add x.val y.val)
  map_smul' r x := Subtype.ext ((literalNodeRatioMul31 k j).map_smul r x.val)

def literalNodeChartFrames31 (j : ℤ) : Pair k 0 ≃ₗ[cone k] Pair k j :=
  LinearEquiv.prodCongr (LinearEquiv.refl (cone k) (↥(UPart k))) (literalNodeWFrame31 k j)

/-- Čech difference expressed in the two chosen trivializations
on the actual affine chart rings, not redefined independently. -/
def literalNodeFramedDelta31 (j : ℤ) : Pair k 0 →ₗ[cone k] Laurent k :=
  (delta k j).comp (literalNodeChartFrames31 k j).toLinearMap

theorem literalNodeFramedDelta_apply31 (j : ℤ) (z : Pair k 0) :
    literalNodeFramedDelta31 k j z =
      z.1.val - literalNodeRatioShift31 k j * z.2.val := rfl

/-- Base change on the actual completed invariant ring using precisely
the existing polynomial-cone map. This is equality of linear maps,
not merely a read on one chosen tensor. -/
theorem literalCompletedNodeFrame_delta31 (j : ℤ) :
    letI : Algebra (cone k) (reflection k).base :=
      (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
    ((delta k j).baseChange (reflection k).base).comp
      ((literalNodeChartFrames31 k j).toLinearMap.baseChange (reflection k).base) =
        (literalNodeFramedDelta31 k j).baseChange (reflection k).base := by
  letI : Algebra (cone k) (reflection k).base :=
    (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
  exact (LinearMap.baseChange_comp (A := (reflection k).base)
    (literalNodeChartFrames31 k j).toLinearMap (delta k j)).symm

theorem literalCompletedNodeFrame_eval31 (j : ℤ) (a : (reflection k).base) (z : Pair k 0) :
    letI : Algebra (cone k) (reflection k).base :=
      (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
    (delta k j).baseChange (reflection k).base
      (TensorProduct.tmul (cone k) a (literalNodeChartFrames31 k j z)) =
        TensorProduct.tmul (cone k) a (z.1.val - literalNodeRatioShift31 k j * z.2.val) := by
  letI : Algebra (cone k) (reflection k).base :=
    (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra
  rw [LinearMap.baseChange_tmul]
  rfl

#print axioms literalNodeRatioShift_unit31
#print axioms literalNodeWFrame31
#print axioms literalNodeFramedDelta_apply31
#print axioms literalCompletedNodeFrame_delta31
#print axioms literalCompletedNodeFrame_eval31
end HigherReconstruction.ResidueDual.Node.Cech
end
