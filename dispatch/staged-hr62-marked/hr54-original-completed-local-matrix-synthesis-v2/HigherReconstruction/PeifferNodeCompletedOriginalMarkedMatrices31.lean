import HigherReconstruction.PeifferNodeCompletedMarkFirstColumn31
import HigherReconstruction.PeifferNodeCompletedMarkUpperFrame31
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

attribute [local instance] literalNodeOriginalCompletionAlgebra31
  literalNodeOriginalConeUAlgebra31 literalNodeOriginalConeWAlgebra31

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
      literalNodeCompletedMarkFrame31 k 1 := literalNodeCompletedFirstColumnFrameT31 k
theorem literalNodeCompletedMarkResJ31 :
    literalCompletedNodeResW31 k (literalCompletedNodeJ31 k) =
      literalNodeCompletedMarkFrame31 k (-1) := literalNodeCompletedFirstColumnFrameJ31 k

private theorem literalNodeCompletedMarkTJ :
    literalNodeCompletedMarkFrame31 k 1 * literalNodeCompletedMarkFrame31 k (-1) = 1 :=
  by
    rw [←literalNodeCompletedMarkResT31,←literalNodeCompletedMarkResJ31]
    exact literalCompletedNodeOverlap_reciprocal31 k

private theorem nodeMarkM2_offConj {A C B : Type*} [Semiring B]
    (f : A → B) (g : C → B) (t j : B)
    (u0 u01 u10 : A) (w0 w01 w10 : C)
    (hU0 : f u0 = 0) (hW0 : g w0 = 0)
    (h01 : f u01 = g w01 * j) (h10 : f u10 = t * g w10) :
    (nodeMarkM2 u0 u01 u10 u0).map f =
      nodeMarkDiag t * (nodeMarkM2 w0 w01 w10 w0).map g * nodeMarkDiag j := by
  simp only [nodeMarkM2_map, nodeMarkM2_conj, hU0, hW0, h01, h10, zero_mul, mul_zero]

private theorem nodeMarkM2_diagConj {A C B : Type*} [CommSemiring B]
    (f : A → B) (g : C → B) (t j s : B) (h : t * j = 1)
    (u1 u0 uS : A) (w1 w0 wS : C)
    (hU1 : f u1 = 1) (hU0 : f u0 = 0) (hUS : f uS = s)
    (hW1 : g w1 = 1) (hW0 : g w0 = 0) (hWS : g wS = s) :
    (nodeMarkM2 u1 u0 u0 uS).map f =
      nodeMarkDiag t * (nodeMarkM2 w1 w0 w0 wS).map g * nodeMarkDiag j := by
  have hss : t * s * j = s := by rw [mul_comm t s, mul_assoc, h, mul_one]
  simp only [nodeMarkM2_map, nodeMarkM2_conj, hU1, hU0, hUS,
    hW1, hW0, hWS, hss, zero_mul, mul_zero]

private theorem literalNodeCompletedMarkUNegOne31 :
    literalCompletedNodeResU31 k (-(1 : LiteralCompletedNodeU31 k)) =
      -(1 : LiteralCompletedNodeOverlap31 k) := by rw [map_neg, map_one]

private theorem literalNodeCompletedMarkWNegOne31 :
    literalCompletedNodeResW31 k (-(1 : LiteralCompletedNodeW31 k)) =
      -(1 : LiteralCompletedNodeOverlap31 k) := by rw [map_neg, map_one]

/-- Whole conjugacy for each of the original four marks, with the same
W-line frame T relative to U and exact original inverse J. This is
a local matrix assertion, not a statement about global sections. -/
theorem literalNodeCompletedMarkConj31 (g : LiteralNodeOriginalMark31) :
    (literalNodeCompletedMarkU31 k g).map (literalCompletedNodeResU31 k) =
      literalNodeCompletedMarkGauge31 k 1 *
        (literalNodeCompletedMarkW31 k g).map (literalCompletedNodeResW31 k) *
          literalNodeCompletedMarkGauge31 k (-1) := by
  cases g
  case e =>
    exact nodeMarkM2_diagConj (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k)
      (literalNodeCompletedMarkFrame31 k 1) (literalNodeCompletedMarkFrame31 k (-1))
      0 (literalNodeCompletedMarkTJ k)
      1 0 0 1 0 0
      (map_one (literalCompletedNodeResU31 k)) (map_zero (literalCompletedNodeResU31 k))
      (map_zero (literalCompletedNodeResU31 k))
      (map_one (literalCompletedNodeResW31 k)) (map_zero (literalCompletedNodeResW31 k))
      (map_zero (literalCompletedNodeResW31 k))
  case z =>
    exact nodeMarkM2_diagConj (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k)
      (literalNodeCompletedMarkFrame31 k 1) (literalNodeCompletedMarkFrame31 k (-1))
      (-1) (literalNodeCompletedMarkTJ k)
      1 0 (-1) 1 0 (-1)
      (map_one (literalCompletedNodeResU31 k)) (map_zero (literalCompletedNodeResU31 k))
      (literalNodeCompletedMarkUNegOne31 k)
      (map_one (literalCompletedNodeResW31 k)) (map_zero (literalCompletedNodeResW31 k))
      (literalNodeCompletedMarkWNegOne31 k)
  case a =>
    exact nodeMarkM2_offConj (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k)
      (literalNodeCompletedMarkFrame31 k 1) (literalNodeCompletedMarkFrame31 k (-1))
      0 (algebraMap (Formal k) (LiteralCompletedNodeU31 k) (reflection k).u) 1
      0 (algebraMap (Formal k) (LiteralCompletedNodeW31 k) (reflection k).w) (literalCompletedNodeJ31 k)
      (map_zero (literalCompletedNodeResU31 k)) (map_zero (literalCompletedNodeResW31 k))
      (literalNodeCompletedUpperAOverlapJ31 k).symm (literalNodeCompletedAFirstLower31 k)
  case b =>
    exact nodeMarkM2_offConj (literalCompletedNodeResU31 k) (literalCompletedNodeResW31 k)
      (literalNodeCompletedMarkFrame31 k 1) (literalNodeCompletedMarkFrame31 k (-1))
      0 (algebraMap (Formal k) (LiteralCompletedNodeU31 k) (reflection k).w) (literalCompletedNodeT31 k)
      0 (algebraMap (Formal k) (LiteralCompletedNodeW31 k) (reflection k).v) 1
      (map_zero (literalCompletedNodeResU31 k)) (map_zero (literalCompletedNodeResW31 k))
      (literalNodeCompletedUpperBOverlapJ31 k).symm (literalNodeCompletedBFirstLower31 k)

#print axioms literalNodeCompletedMarkResT31
#print axioms literalNodeCompletedMarkResJ31
#print axioms literalNodeCompletedMarkUpperColumns31
#print axioms literalNodeCompletedMarkConj31
end HigherReconstruction.ResidueDual.Node.Cech
end
