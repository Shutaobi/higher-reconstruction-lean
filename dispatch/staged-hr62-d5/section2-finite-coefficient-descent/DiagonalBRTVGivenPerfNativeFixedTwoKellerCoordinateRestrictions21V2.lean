import HigherReconstruction.DiagonalBRTVGivenPerfNativeFixedTwoKellerRestrictions21
import HigherReconstruction.DiagonalBRTVActualChartLiteralGraphAxisClass21

/-! The actual right native coordinate word restricts on *both* literal
singleton Keller cuts in the same pre-twist Hull. The cut at X takes
the supplied pre-twist label, not a replacement image or a twist.
The equality is on all cochain slots, not an equality only of H⁰
endomorphism classes or a claimed diagonal-action naturality for p. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita Fibre
open Table.Walk
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

def nativeKellerLiteralPointCoordinateStrict21
    (hb : Splits F b) (Q : (literalPrintedCoordinateHull21 hb).Obj) (i : I) :
    (Table.single ((literalPrintedCoordinateHull21 hb).dg.atLabel Q)).Strict where
  z _ := (literalPrintedHullCoordinateStrict21 hb i).z Q
  commute := by
    intro _ _ n f
    exact (literalPrintedHullCoordinateStrict21 hb i).commute (x:=Q) (y:=Q) (n:=n) f

theorem nativeFixedTwoKellerCoordinateRestrictions21
    (hb : Splits F b) (X : (literalPrintedCoordinateHull21 hb).Obj) (i : I) :
    let H := literalPrintedCoordinateHull21 hb
    let K₁ : H.Obj := literalPrintedCoordinateHullPoint21 hb
    let β := literalPrintedHullCoordinateWord21 hb i
    Cycle.restrict (nativeKellerLiteralPointIn_total21 (C:=H) X) β =
        Cycle.fromCenter (nativeKellerLiteralPointCoordinateStrict21 hb X i) ∧
      Cycle.restrict (nativeKellerLiteralPointIn_total21 (C:=H) K₁) β =
        Cycle.fromCenter (nativeKellerLiteralPointCoordinateStrict21 hb K₁ i) := by
  intro H K₁ β
  have hβ : β = Cycle.fromCenter (literalPrintedHullCoordinateStrict21 hb i) :=
    literalPrintedHullCoordinateWord_fromCenter21 hb i
  have readAt (Q : H.Obj) :
      Cycle.restrict (nativeKellerLiteralPointIn_total21 (C:=H) Q) β =
        Cycle.fromCenter (nativeKellerLiteralPointCoordinateStrict21 hb Q i) := by
    let e := nativeKellerLiteralPointIn21 (C:=H) Q
    let he := nativeKellerLiteralPointIn_total21 (C:=H) Q
    calc
      _ = Cycle.restrict he (Cycle.fromCenter (literalPrintedHullCoordinateStrict21 hb i)) :=
        congrArg (fun c : Cycle H.dg 0 => Cycle.restrict he c) hβ
      _ = _ := Cycle.restrict_fromCenter_of_raw21 e he
        (nativeKellerLiteralPointCoordinateStrict21 hb Q i)
        (literalPrintedHullCoordinateStrict21 hb i) (fun _ => rfl)
  exact ⟨readAt X,readAt K₁⟩

#print axioms nativeKellerLiteralPointCoordinateStrict21
#print axioms nativeFixedTwoKellerCoordinateRestrictions21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
