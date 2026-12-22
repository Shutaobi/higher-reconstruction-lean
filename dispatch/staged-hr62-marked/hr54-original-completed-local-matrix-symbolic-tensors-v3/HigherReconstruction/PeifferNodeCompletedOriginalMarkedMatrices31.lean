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

section Coordinates
variable (D A F : Type*) [CommRing D] [CommRing A] [CommRing F] [Algebra D A] [Algebra D F]

private def nodeMarkTensorScalar31 (x : F) : F ⊗[D] A := x ⊗ₜ[D] (1 : A)

private def nodeMarkTensorU31 (u w : F) (t : F ⊗[D] A) :
    LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) (F ⊗[D] A)
  | .e => nodeMarkM2 1 0 0 0
  | .z => nodeMarkM2 1 0 0 (-1)
  | .a => nodeMarkM2 0 (nodeMarkTensorScalar31 D A F u) 1 0
  | .b => nodeMarkM2 0 (nodeMarkTensorScalar31 D A F w) t 0

private def nodeMarkTensorW31 (w v : F) (j : F ⊗[D] A) :
    LiteralNodeOriginalMark31 → Matrix (Fin 2) (Fin 2) (F ⊗[D] A)
  | .e => nodeMarkM2 1 0 0 0
  | .z => nodeMarkM2 1 0 0 (-1)
  | .a => nodeMarkM2 0 (nodeMarkTensorScalar31 D A F w) j 0
  | .b => nodeMarkM2 0 (nodeMarkTensorScalar31 D A F v) 1 0

private def nodeMarkTensorGauge31 (t : A) :
    Matrix (Fin 2) (Fin 2) (F ⊗[D] A) := nodeMarkDiag ((1 : F) ⊗ₜ[D] t)
end Coordinates

section Restrict
variable (D A C B F : Type*) [CommRing D] [CommRing A] [CommRing C] [CommRing B] [CommRing F]
  [Algebra D A] [Algebra D C] [Algebra D B] [Algebra D F]
  [Algebra A B] [Algebra C B] [IsScalarTower D A B] [IsScalarTower D C B]

local notation "ru" => literalTensorNodeRestriction31 D A B F
local notation "rwMap" => literalTensorNodeRestriction31 D C B F

private theorem nodeMarkTensorConj31 (u w v : F) (tU : F ⊗[D] A) (jW : F ⊗[D] C)
    (t j : B) (ht : ru tU = (1 : F) ⊗ₜ[D] t) (hj : rwMap jW = (1 : F) ⊗ₜ[D] j)
    (hrecip : ru tU * rwMap jW = 1)
    (hwj : rwMap (nodeMarkTensorScalar31 D C F w) * ((1 : F) ⊗ₜ[D] j) =
      ru (nodeMarkTensorScalar31 D A F u))
    (hvj : rwMap (nodeMarkTensorScalar31 D C F v) * ((1 : F) ⊗ₜ[D] j) =
      ru (nodeMarkTensorScalar31 D A F w))
    (ha : ru 1 = ((1 : F) ⊗ₜ[D] t) * rwMap jW)
    (hb : ru tU = ((1 : F) ⊗ₜ[D] t) * rwMap 1)
    (g : LiteralNodeOriginalMark31) :
    (nodeMarkTensorU31 D A F u w tU g).map ru =
      nodeMarkTensorGauge31 D B F t * (nodeMarkTensorW31 D C F w v jW g).map rwMap *
        nodeMarkTensorGauge31 D B F j := by
  have hTJ : ((1 : F) ⊗ₜ[D] t) * ((1 : F) ⊗ₜ[D] j) = 1 := by
    rw [←ht, ←hj]
    exact hrecip
  cases g with
  | e =>
    exact nodeMarkM2_diagConj ru rwMap _ _ 0 hTJ 1 0 0 1 0 0
      (map_one ru) (map_zero ru) (map_zero ru)
      (map_one rwMap) (map_zero rwMap) (map_zero rwMap)
  | z =>
    have heU : ru (-1) = -1 := by rw [map_neg, map_one]
    have heW : rwMap (-1) = -1 := by rw [map_neg, map_one]
    exact nodeMarkM2_diagConj ru rwMap _ _ (-1) hTJ 1 0 (-1) 1 0 (-1)
      (map_one ru) (map_zero ru) heU (map_one rwMap) (map_zero rwMap) heW
  | a =>
    exact nodeMarkM2_offConj ru rwMap _ _ 0 (nodeMarkTensorScalar31 D A F u) 1
      0 (nodeMarkTensorScalar31 D C F w) jW (map_zero ru) (map_zero rwMap) hwj.symm ha
  | b =>
    exact nodeMarkM2_offConj ru rwMap _ _ 0 (nodeMarkTensorScalar31 D A F w) tU
      0 (nodeMarkTensorScalar31 D C F v) 1 (map_zero ru) (map_zero rwMap) hvj.symm hb
end Restrict

variable (k : Type u) [Field k]
attribute [local instance] literalNodeOriginalCompletionAlgebra31

private def literalNodeCompletedMarkScalarU31 :=
  @nodeMarkTensorScalar31 ↥(cone k) ↥(chartU k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)

private def literalNodeCompletedMarkScalarW31 :=
  @nodeMarkTensorScalar31 ↥(cone k) ↥(chartW k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)

def literalNodeCompletedMarkU31 :=
  @nodeMarkTensorU31 ↥(cone k) ↥(chartU k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (reflection k).u (reflection k).w (literalCompletedNodeT31 k)

def literalNodeCompletedMarkW31 :=
  @nodeMarkTensorW31 ↥(cone k) ↥(chartW k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartW k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeWAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (reflection k).w (reflection k).v (literalCompletedNodeJ31 k)

/-- The scalar edge is exactly tensor inclusion c ↦ c ⊗ 1.
Read the four entries from the actual original a,b operators. -/
theorem literalNodeCompletedMarkUpperColumns31 [NeZero (2 : k)] :
    (literalNodeCompletedMarkU31 k .a) 0 1 =
      literalNodeCompletedMarkScalarU31 k ((literalNodeOriginalMarkedOp31 k .a (0,(reflection k).A)).1) ∧
    (literalNodeCompletedMarkW31 k .a) 0 1 =
      literalNodeCompletedMarkScalarW31 k ((literalNodeOriginalMarkedOp31 k .a (0,(reflection k).B)).1) ∧
    (literalNodeCompletedMarkU31 k .b) 0 1 =
      literalNodeCompletedMarkScalarU31 k ((literalNodeOriginalMarkedOp31 k .b (0,(reflection k).A)).1) ∧
    (literalNodeCompletedMarkW31 k .b) 0 1 =
      literalNodeCompletedMarkScalarW31 k ((literalNodeOriginalMarkedOp31 k .b (0,(reflection k).B)).1) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg (fun x : (reflection k).V => literalNodeCompletedMarkScalarU31 k x.1)
      (literalNodeOriginalAColumns31 k).2.1).symm
  · exact (congrArg (fun x : (reflection k).V => literalNodeCompletedMarkScalarW31 k x.1)
      (literalNodeOriginalAColumns31 k).2.2).symm
  · exact (congrArg (fun x : (reflection k).V => literalNodeCompletedMarkScalarU31 k x.1)
      (literalNodeOriginalBColumns31 k).2.1).symm
  · exact (congrArg (fun x : (reflection k).V => literalNodeCompletedMarkScalarW31 k x.1)
      (literalNodeOriginalBColumns31 k).2.2).symm

def literalNodeCompletedMarkFrame31 (j : ℤ) : LiteralCompletedNodeOverlap31 k :=
  (1 : Formal k) ⊗ₜ[cone k] literalNodeRatioShift31 k j

def literalNodeCompletedMarkGauge31 (j : ℤ) :=
  @nodeMarkTensorGauge31 ↥(cone k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeRatioShift31 k j)

theorem literalNodeCompletedMarkResT31 :
    literalCompletedNodeResU31 k (literalCompletedNodeT31 k) =
      literalNodeCompletedMarkFrame31 k 1 := literalNodeCompletedFirstColumnFrameT31 k
theorem literalNodeCompletedMarkResJ31 :
    literalCompletedNodeResW31 k (literalCompletedNodeJ31 k) =
      literalNodeCompletedMarkFrame31 k (-1) := literalNodeCompletedFirstColumnFrameJ31 k

/-- The instance arguments are fixed once at the actual original chart
tensor products. It is the same (not transposed) conjugacy by
diag(1,T) and diag(1,J) for each of the four displayed original marks. -/
def literalNodeCompletedMarkConj31 :=
  @nodeMarkTensorConj31 ↥(cone k) ↥(chartU k) ↥(chartW k) (Laurent k) ↥(Formal k)
    (inferInstanceAs (CommRing ↥(cone k))) (inferInstanceAs (CommRing ↥(chartU k)))
    (inferInstanceAs (CommRing ↥(chartW k))) (inferInstanceAs (CommRing (Laurent k)))
    (inferInstanceAs (CommRing ↥(Formal k)))
    (literalNodeOriginalConeUAlgebra31 k) (literalNodeOriginalConeWAlgebra31 k)
    (literalNodeOriginalConeOverlapAlgebra31 k) (literalNodeOriginalCompletionAlgebra31 k)
    (literalNodeOverlapUAlgebra31 k) (literalNodeOverlapWAlgebra31 k)
    (literalNodeOriginalConeUTower31 k) (literalNodeOriginalConeWTower31 k)
    (reflection k).u (reflection k).w (reflection k).v
    (literalCompletedNodeT31 k) (literalCompletedNodeJ31 k)
    (literalNodeRatioShift31 k 1) (literalNodeRatioShift31 k (-1))
    (literalNodeCompletedMarkResT31 k) (literalNodeCompletedMarkResJ31 k)
    (literalCompletedNodeOverlap_reciprocal31 k)
    (literalNodeCompletedUpperAOverlapJ31 k) (literalNodeCompletedUpperBOverlapJ31 k)
    (literalNodeCompletedAFirstLower31 k) (literalNodeCompletedBFirstLower31 k)

#print axioms literalNodeCompletedMarkResT31
#print axioms literalNodeCompletedMarkResJ31
#print axioms literalNodeCompletedMarkUpperColumns31
#print axioms literalNodeCompletedMarkConj31
end HigherReconstruction.ResidueDual.Node.Cech
end
