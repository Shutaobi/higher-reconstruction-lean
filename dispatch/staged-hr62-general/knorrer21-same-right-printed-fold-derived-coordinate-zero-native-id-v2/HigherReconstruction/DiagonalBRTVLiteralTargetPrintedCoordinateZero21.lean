import HigherReconstruction.DiagonalBRTVLiteralTargetDualGeneratorDerivedAction21
import HigherReconstruction.DiagonalBRTVPrintedPointFoldNativeScalarPowers21

/-! The original right printed Fold has zero derived coordinate
evaluation for this same actual right zero-word. Its scalar cycle is
a boundary transported from the literal residue's native identity.
The transported left generator is not assumed coordinate-null. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {S : Type w}

private theorem mapPrintedScalarBoundary21 {C D : Table.{u,v,w} k S}
    (J : C.Arrow D) (X : S) (z : (C.hom X X).X 0)
    (b : C.DegreeMinusOneBoundary21 X z) :
    D.DegreeMinusOneBoundary21 X ((J.f X X).app 0 z) := by
  obtain ⟨h,hh⟩ := b
  refine ⟨(J.f X X).app (-1) h,?_⟩
  exact ((J.f X X).comm (-1) h).trans
    (congrArg (fun x : (C.hom X X).X ((-1 : ℤ)+1) => (J.f X X).app ((-1 : ℤ)+1) x) hh)

#print axioms mapPrintedScalarBoundary21
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.PointRecovery.Morita.Z2
open Characteristic.Upper (Ar)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]

/-! Read the scalar using the existing native table identity before
specializing to the printed object. Its scalar multiplication is in A. -/
theorem literalNativeStrictScalar_chartModelId21
    (φ : k →+* A) (F a : A) (Q : Label F) :
    let one : Ar (castProbe Q) (castProbe Q) 0 := (modelCat φ F).dg.id Q
    ((literalNativeStrictScalar21 φ F a).z Q).val = (chart φ F).e Q Q 0 (a • one) := rfl

#print axioms literalNativeStrictScalar_chartModelId21
end HigherReconstruction.PointRecovery.Morita.Z2

namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Characteristic.Upper (Ar H)
open DiagonalRight
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalTargetCoordinatePrintedFold_boundary21 (hb : Splits F b) (i : I) :
    let K₀ := nativeAllKoszulPrintedPointLabel31 hb
    (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z K₀).val := by
  let φ := algebraMap k (P k I)
  let K₀ := nativeAllKoszulPrintedPointLabel31 hb
  let C := printedPointFoldNativeEnd21 hb
  let one : C.X 0 := (Z2.modelCat φ F).dg.id K₀
  have e : (-1 : ℤ) + 1 = 0 := rfl
  let z : C.X ((-1 : ℤ)+1) := cast (congrArg C.X e.symm) one
  have h0 : C.d 0 one = 0 := (Z2.modelCat φ F).dg.closed K₀
  have hz : C.d ((-1 : ℤ)+1) z = 0 := h0
  obtain ⟨h,hh⟩ := printedPointFoldNativeVariable_boundary21 hb i (-1) z hz
  let x : C.X 0 := (MvPowerSeries.X i : P k I) • one
  have hModel : (Z2.modelCat φ F).dg.DegreeMinusOneBoundary21 K₀ x := ⟨h,hh⟩
  let xChart : ((literalTargetCoordinateTable21 F).hom K₀ K₀).X 0 :=
    (Z2.chart φ F).e K₀ K₀ 0 x
  have hChart : (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀ xChart :=
    Table.mapPrintedScalarBoundary21 (Z2.chart φ F).forward K₀ x hModel
  have hRead : ((Z2.literalNativeStrictScalar21 φ F (MvPowerSeries.X i)).z K₀).val = xChart :=
    Z2.literalNativeStrictScalar_chartModelId21 φ F (MvPowerSeries.X i) K₀
  change (literalTargetCoordinateTable21 F).DegreeMinusOneBoundary21 K₀
    ((Z2.literalNativeStrictScalar21 φ F (MvPowerSeries.X i)).z K₀).val
  rw [hRead]
  exact hChart

theorem literalTargetCoordinateCenter_atPrinted_zero21
    (M : Hoch.Model (literalTargetCoordinateTable21 F)) (hb : Splits F b) (i : I) :
    (literalTargetCoordinateCenter21 M i).val (nativeAllKoszulPrintedPointLabel31 hb) = 0 :=
  (literalTargetCoordinateCenter_zero_iff21 M i (nativeAllKoszulPrintedPointLabel31 hb)).mpr
    (literalTargetCoordinatePrintedFold_boundary21 hb i)

#print axioms literalTargetCoordinatePrintedFold_boundary21
#print axioms literalTargetCoordinateCenter_atPrinted_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
