import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorScalar21
import HigherReconstruction.DiagonalBRTVTableDegreeMinusOneBoundary21
import HigherReconstruction.DiagonalWalkModel
import HigherReconstruction.DiagonalTargetScalar

/-! Read the derived evaluation of the same target coordinate word.
The actual word has degree 0, the shifted Hochschild model class has
degree -1, and the evaluated endomorphism class has degree 0.
Only the last can vanish by an endomorphism boundary at a label. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalClasses (cycles cls cls_eq)
open DiagonalEnriched (boundaries boundary_at)
universe u v w
variable {k : Type u} [Field k] {S : Type w}

theorem degreeZero_iff_degreeMinusOneBoundary21
    (C : Table.{u,v,w} k S) (X : S) (x : C.ZMap X X 0) :
    degreeZero x = 0 ↔ C.DegreeMinusOneBoundary21 X x.val := by
  change cls (C.hom X X) 0 x = 0 ↔ C.DegreeMinusOneBoundary21 X x.val
  constructor
  · intro h
    exact PointRecovery.class_at_zero x h
  · intro h
    have hb := boundary_at (D:=C.hom X X) (n:=(-1))
    norm_num at hb
    have hm : x.val ∈ boundaries (C.hom X X) 0 := (hb _).mpr h
    have e : cls (C.hom X X) 0 x = cls (C.hom X X) 0 (0 : cycles (C.hom X X) 0) := by
      apply (cls_eq _ _).mpr
      change x.val - 0 ∈ boundaries (C.hom X X) 0
      rw [sub_zero]
      exact hm
    exact e.trans (map_zero _)

#print axioms degreeZero_iff_degreeMinusOneBoundary21
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k]
variable {F : P k I} {b : I → P k I}

abbrev literalTargetCoordinateTable21 (F : P k I) :=
  (Z2.literal (algebraMap k (P k I)) F).dg

def literalTargetCoordinateCenter21 (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (i : I) : (literalTargetCoordinateTable21 F).Center :=
  M.reading.act (M.cls (Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i)))

theorem literalTargetCoordinateCenter_read21 (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (i : I) (Q : Z2.Label F) :
    (literalTargetCoordinateCenter21 M i).val Q = Table.degreeZero
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q) := by
  let s := Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
  let c := Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
  let x : M.reading.Rep := ⟨c⟩
  have hv : (literalTargetCoordinateCenter21 M i).val Q = Table.degreeZero (c.jet.z Q) :=
    M.reading.value x Q
  have hc : c.jet.z Q = s.z Q :=
    congrFun (Table.Walk.Cycle.central_head s) Q
  exact hv.trans (congrArg (fun z : (literalTargetCoordinateTable21 F).ZMap Q Q 0 =>
    Table.degreeZero z) hc)

theorem literalTargetCoordinateCenter_zero_iff21 (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (i : I) (Q : Z2.Label F) :
    (literalTargetCoordinateCenter21 M i).val Q = 0 ↔
      (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 Q
        ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q).val := by
  rw [literalTargetCoordinateCenter_read21]
  exact Table.degreeZero_iff_degreeMinusOneBoundary21 _ _ _

theorem literalTargetCoordinateCenter_twoGenerators21 [Fintype I]
    (M : Hoch.Model (literalTargetCoordinateTable21 F)) (hb : Splits F b)
    (Z : Z2.Label F) (i : I) :
    let K₀ := nativeAllKoszulPrintedPointLabel31 hb
    let c := literalTargetCoordinateCenter21 M i
    let s := Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
    (c.val Z = 0 ↔ (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 Z (s.z Z).val) ∧
    (c.val K₀ = 0 ↔ (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀ (s.z K₀).val) :=
  ⟨literalTargetCoordinateCenter_zero_iff21 M i Z,
    literalTargetCoordinateCenter_zero_iff21 M i (nativeAllKoszulPrintedPointLabel31 hb)⟩

#print axioms literalTargetCoordinateCenter21
#print axioms literalTargetCoordinateCenter_read21
#print axioms literalTargetCoordinateCenter_twoGenerators21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
