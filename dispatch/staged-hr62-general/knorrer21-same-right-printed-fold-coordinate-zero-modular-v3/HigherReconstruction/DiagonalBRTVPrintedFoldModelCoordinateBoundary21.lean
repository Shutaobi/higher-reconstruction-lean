import HigherReconstruction.DiagonalBRTVPrintedPointFoldNativeScalarPowers21
import HigherReconstruction.DiagonalBRTVTableDegreeMinusOneBoundary21

/-! The native printed Fold model's actual scalar identity has a
degree −1 primitive from its original curvature differential.
No literal chart or derived evaluation is elaborated in this leaf. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

abbrev printedFoldCoordinateModelTable21 (F : P k I) :=
  (Z2.modelCat (algebraMap k (P k I)) F).dg

def printedFoldModelCoordinate21 (hb : Splits F b) (i : I) :
    let Q := nativeAllKoszulPrintedPointLabel31 hb
    ((printedFoldCoordinateModelTable21 F).hom Q Q).X 0 :=
  let Q := nativeAllKoszulPrintedPointLabel31 hb
  let one : (printedPointFoldNativeEnd21 hb).X 0 := (printedFoldCoordinateModelTable21 F).id Q
  (MvPowerSeries.X i : P k I) • one

theorem printedFoldModelCoordinate_boundary21 (hb : Splits F b) (i : I) :
    (printedFoldCoordinateModelTable21 F).DegreeMinusOneBoundary21
      (nativeAllKoszulPrintedPointLabel31 hb) (printedFoldModelCoordinate21 hb i) := by
  let Q := nativeAllKoszulPrintedPointLabel31 hb
  let C := printedPointFoldNativeEnd21 hb
  let one : C.X 0 := (printedFoldCoordinateModelTable21 F).id Q
  have e : (-1 : ℤ) + 1 = 0 := rfl
  let z : C.X ((-1 : ℤ)+1) := cast (congrArg C.X e.symm) one
  have h0 : C.d 0 one = 0 := (printedFoldCoordinateModelTable21 F).closed Q
  have hz : C.d ((-1 : ℤ)+1) z = 0 := h0
  obtain ⟨h,hh⟩ := printedPointFoldNativeVariable_boundary21 hb i (-1) z hz
  refine ⟨h,?_⟩
  exact hh

#print axioms printedFoldModelCoordinate21
#print axioms printedFoldModelCoordinate_boundary21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
