import HigherReconstruction.PeifferNodeCompletedLiteralOverlap31
import HigherReconstruction.PeifferNodeCompletedBlowupFrame31
import HigherReconstruction.PeifferNodeOriginalMarkedEndColumns31
import Mathlib.Data.Matrix.Mul

/-! The original marked matrices on the same completed affine
node charts. The checked positive O(1) Frame changes basis by
diag(1,T); neither an opposite nor a transpose is used. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Cech
open TensorProduct
universe u
variable (k : Type u) [Field k]

private def nodeMarkM2 {C : Type*} (a b c d : C) : Matrix (Fin 2) (Fin 2) C :=
  fun i j => if i=0 then (if j=0 then a else b) else (if j=0 then c else d)

private theorem nodeMarkM2_map {C D : Type*} (f : C → D) (a b c d : C) :
    (nodeMarkM2 a b c d).map f = nodeMarkM2 (f a) (f b) (f c) (f d) := by
  ext i j
  by_cases hi : i=0 <;> by_cases hj : j=0 <;> simp [nodeMarkM2,hi,hj]

private def nodeMarkDiag {C : Type*} [Semiring C] (t : C) : Matrix (Fin 2) (Fin 2) C :=
  Matrix.diagonal (fun i => if i=0 then 1 else t)

private theorem nodeMarkM2_conj {C : Type*} [Semiring C] (t j a b c d : C) :
    nodeMarkDiag t * nodeMarkM2 a b c d * nodeMarkDiag j =
      nodeMarkM2 a (b*j) (t*c) (t*d*j) := by
  ext i l
  change (Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else t) *
    nodeMarkM2 a b c d * Matrix.diagonal (fun i : Fin 2 => if i=0 then 1 else j)) i l = _
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hi : i=0 <;> by_cases hl : l=0 <;> simp [nodeMarkM2,hi,hl]

local instance : Algebra (cone k) (Formal k) :=
  (baseEval (reflection k) (formalS k)).toRingHom.toAlgebra

def literalNodeCompletedMarkU31 : LiteralNodeOriginalMark31 →
    Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeU31 k)
  | .e => nodeMarkM2 1 0 0 0
  | .z => nodeMarkM2 1 0 0 (-1)
  | .a => nodeMarkM2 0 (algebraMap (Formal k) _ (reflection k).u) 1 0
  | .b => nodeMarkM2 0 (algebraMap (Formal k) _ (reflection k).w) (literalCompletedNodeT31 k) 0

def literalNodeCompletedMarkW31 : LiteralNodeOriginalMark31 →
    Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeW31 k)
  | .e => nodeMarkM2 1 0 0 0
  | .z => nodeMarkM2 1 0 0 (-1)
  | .a => nodeMarkM2 0 (algebraMap (Formal k) _ (reflection k).w) (literalCompletedNodeJ31 k) 0
  | .b => nodeMarkM2 0 (algebraMap (Formal k) _ (reflection k).v) 1 0

/-- The off-diagonal map into the original free summand is read
from the actual endomorphisms on the two original line frames. -/
theorem literalNodeCompletedMarkUpperColumns31 [NeZero (2:k)] :
    (literalNodeCompletedMarkU31 k .a) 0 1 =
      algebraMap (Formal k) (LiteralCompletedNodeU31 k)
        ((literalNodeOriginalMarkedOp31 k .a (0,(reflection k).A)).1) ∧
    (literalNodeCompletedMarkW31 k .a) 0 1 =
      algebraMap (Formal k) (LiteralCompletedNodeW31 k)
        ((literalNodeOriginalMarkedOp31 k .a (0,(reflection k).B)).1) ∧
    (literalNodeCompletedMarkU31 k .b) 0 1 =
      algebraMap (Formal k) (LiteralCompletedNodeU31 k)
        ((literalNodeOriginalMarkedOp31 k .b (0,(reflection k).A)).1) ∧
    (literalNodeCompletedMarkW31 k .b) 0 1 =
      algebraMap (Formal k) (LiteralCompletedNodeW31 k)
        ((literalNodeOriginalMarkedOp31 k .b (0,(reflection k).B)).1) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (fun x : (reflection k).V =>
      algebraMap (Formal k) (LiteralCompletedNodeU31 k) x.1) (literalNodeOriginalAColumns31 k).2.1).symm
  · exact (congrArg (fun x : (reflection k).V =>
      algebraMap (Formal k) (LiteralCompletedNodeW31 k) x.1) (literalNodeOriginalAColumns31 k).2.2).symm
  · exact (congrArg (fun x : (reflection k).V =>
      algebraMap (Formal k) (LiteralCompletedNodeU31 k) x.1) (literalNodeOriginalBColumns31 k).2.1).symm
  · exact (congrArg (fun x : (reflection k).V =>
      algebraMap (Formal k) (LiteralCompletedNodeW31 k) x.1) (literalNodeOriginalBColumns31 k).2.2).symm

def literalNodeCompletedMarkFrame31 (j : ℤ) : LiteralCompletedNodeOverlap31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k j

def literalNodeCompletedMarkGauge31 (j : ℤ) :
    Matrix (Fin 2) (Fin 2) (LiteralCompletedNodeOverlap31 k) :=
  nodeMarkDiag (literalNodeCompletedMarkFrame31 k j)

theorem literalNodeCompletedMarkResT31 :
    literalCompletedNodeResU31 k (literalCompletedNodeT31 k) =
      literalNodeCompletedMarkFrame31 k 1 := rfl
theorem literalNodeCompletedMarkResJ31 :
    literalCompletedNodeResW31 k (literalCompletedNodeJ31 k) =
      literalNodeCompletedMarkFrame31 k (-1) := rfl

private theorem literalNodeCompletedMarkTJ :
    literalNodeCompletedMarkFrame31 k 1 * literalNodeCompletedMarkFrame31 k (-1) = 1 :=
  by
    rw [←literalNodeCompletedMarkResT31,←literalNodeCompletedMarkResJ31]
    exact literalCompletedNodeOverlap_reciprocal31 k

private theorem literalNodeCompletedMarkScalar (x : cone k) :
    algebraMap (Formal k) (LiteralCompletedNodeOverlap31 k) (baseEval (reflection k) (formalS k) x) =
      (1 : Formal k) ⊗ₜ[cone k] (x : Laurent k) := by
  change (algebraMap (cone k) (Formal k) x ⊗ₜ[cone k] (1 : Laurent k)) =
    (1 : Formal k) ⊗ₜ[cone k] algebraMap (cone k) (Laurent k) x
  exact Algebra.TensorProduct.tmul_one_eq_one_tmul x

private theorem literalNodeCompletedMarkWJ :
    algebraMap (Formal k) (LiteralCompletedNodeOverlap31 k) (reflection k).w *
      literalNodeCompletedMarkFrame31 k (-1) =
      algebraMap (Formal k) (LiteralCompletedNodeOverlap31 k) (reflection k).u := by
  rw [←evalW (reflection k) (formalS k),←evalU (reflection k) (formalS k),
    literalNodeCompletedMarkScalar,literalNodeCompletedMarkScalar]
  change ((1 : Formal k) ⊗ₜ[cone k] W k) * ((1 : Formal k) ⊗ₜ[cone k] J k) =
    (1 : Formal k) ⊗ₜ[cone k] U k
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,WJ]

private theorem literalNodeCompletedMarkVJ :
    algebraMap (Formal k) (LiteralCompletedNodeOverlap31 k) (reflection k).v *
      literalNodeCompletedMarkFrame31 k (-1) =
      algebraMap (Formal k) (LiteralCompletedNodeOverlap31 k) (reflection k).w := by
  rw [←evalV (reflection k) (formalS k),←evalW (reflection k) (formalS k),
    literalNodeCompletedMarkScalar,literalNodeCompletedMarkScalar]
  change ((1 : Formal k) ⊗ₜ[cone k] V k) * ((1 : Formal k) ⊗ₜ[cone k] J k) =
    (1 : Formal k) ⊗ₜ[cone k] W k
  rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,VJ]

theorem literalNodeCompletedMarkConj31 (g : LiteralNodeOriginalMark31) :
    (literalNodeCompletedMarkU31 k g).map (literalCompletedNodeResU31 k) =
      literalNodeCompletedMarkGauge31 k 1 *
        (literalNodeCompletedMarkW31 k g).map (literalCompletedNodeResW31 k) *
          literalNodeCompletedMarkGauge31 k (-1) := by
  cases g
  case e =>
    simp only [literalNodeCompletedMarkU31,literalNodeCompletedMarkW31,nodeMarkM2_map,map_zero,map_one,
      literalNodeCompletedMarkGauge31,nodeMarkM2_conj,zero_mul,mul_zero]
  case z =>
    have hn : literalNodeCompletedMarkFrame31 k 1 * (-(1 : LiteralCompletedNodeOverlap31 k)) *
        literalNodeCompletedMarkFrame31 k (-1) = -1 := by
      rw [mul_neg,mul_one,neg_mul,literalNodeCompletedMarkTJ]
    simp only [literalNodeCompletedMarkU31,literalNodeCompletedMarkW31,nodeMarkM2_map,map_zero,map_one,
      map_neg,literalNodeCompletedMarkGauge31,nodeMarkM2_conj,zero_mul,mul_zero,hn]
  case a =>
    simp only [literalNodeCompletedMarkU31,literalNodeCompletedMarkW31,nodeMarkM2_map,map_zero,map_one,
      AlgHom.commutes,literalNodeCompletedMarkGauge31,nodeMarkM2_conj,literalNodeCompletedMarkResJ31,
      literalNodeCompletedMarkTJ,literalNodeCompletedMarkWJ,mul_zero,zero_mul]
  case b =>
    simp only [literalNodeCompletedMarkU31,literalNodeCompletedMarkW31,nodeMarkM2_map,map_zero,map_one,
      AlgHom.commutes,literalNodeCompletedMarkGauge31,nodeMarkM2_conj,literalNodeCompletedMarkResT31,
      literalNodeCompletedMarkVJ,mul_one,mul_zero,zero_mul]

#print axioms literalNodeCompletedMarkResT31
#print axioms literalNodeCompletedMarkResJ31
#print axioms literalNodeCompletedMarkUpperColumns31
#print axioms literalNodeCompletedMarkConj31
end HigherReconstruction.ResidueDual.Node.Cech
end
