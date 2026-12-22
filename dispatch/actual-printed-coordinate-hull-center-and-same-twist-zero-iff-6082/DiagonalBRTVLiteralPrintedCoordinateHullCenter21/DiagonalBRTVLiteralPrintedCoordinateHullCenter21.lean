import HigherReconstruction.DiagonalBRTVLiteralTargetPrintedCoordinateZero21

/-! The actual same coordinate evaluation on the unchanged right
literal residue Hull. Fullness literally retains each degree-zero
endomorphism class, including its zero value at the printed point. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

abbrev literalPrintedCoordinateHull21 (hb : Splits F b) :=
  (ordinary F).model.hull (nativeAllKoszulPrintedPointLabel31 hb)

abbrev literalPrintedCoordinateHullPoint21 (hb : Splits F b) :
    (literalPrintedCoordinateHull21 hb).Obj :=
  ⟨nativeAllKoszulPrintedPointLabel31 hb,Table.Hull.base⟩

def literalPrintedCoordinateHullCenter21 (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (hb : Splits F b) (i : I) : (literalPrintedCoordinateHull21 hb).dg.Center where
  val Q := (literalTargetCoordinateCenter21 M i).val Q.val
  natural {x y} f := (literalTargetCoordinateCenter21 M i).natural f

theorem literalPrintedCoordinateHullCenter_read21
    (M : Hoch.Model (literalTargetCoordinateTable21 F)) (hb : Splits F b)
    (i : I) (Q : (literalPrintedCoordinateHull21 hb).Obj) :
    (literalPrintedCoordinateHullCenter21 M hb i).val Q =
      (literalTargetCoordinateCenter21 M i).val Q.val := rfl

theorem literalPrintedCoordinateHullCenter_atPoint_zero21
    (M : Hoch.Model (literalTargetCoordinateTable21 F)) (hb : Splits F b) (i : I) :
    (literalPrintedCoordinateHullCenter21 M hb i).val (literalPrintedCoordinateHullPoint21 hb) = 0 :=
  literalTargetCoordinateCenter_atPrinted_zero21 M hb i

#print axioms literalPrintedCoordinateHullCenter21
#print axioms literalPrintedCoordinateHullCenter_read21
#print axioms literalPrintedCoordinateHullCenter_atPoint_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
