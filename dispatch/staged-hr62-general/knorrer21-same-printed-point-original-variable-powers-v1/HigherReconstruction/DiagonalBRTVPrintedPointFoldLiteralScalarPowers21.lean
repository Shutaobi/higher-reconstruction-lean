import HigherReconstruction.DiagonalBRTVPrintedPointFoldNativeScalarPowers21
import HigherReconstruction.DiagonalDGAClasses

/-! On the same printed Fold, the actual scalar-class input for the
literal chart holds with e_i = 1. The chart maps cycles before taking
their quotient classes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalOrdinary DiagonalMixed DiagonalRight
open PointRecovery PointRecovery.Morita
open DiagonalClasses (cycles cls onCycles onH)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I} (hb : Splits F b)

private abbrev printedPointFoldLiteralEnd21 :=
  (Z2.literal (algebraMap k (P k I)) F).dg.hom (nativeAllKoszulPrintedPointLabel31 hb)
    (nativeAllKoszulPrintedPointLabel31 hb)

private abbrev printedPointFoldChartChain21 :=
  (Z2.chart (algebraMap k (P k I)) F).forward.f (nativeAllKoszulPrintedPointLabel31 hb)
    (nativeAllKoszulPrintedPointLabel31 hb)

theorem printedPointFoldLiteralVariablePowerClass_zero21 (i : I) (n : ℤ)
    (z : cycles (printedPointFoldNativeEnd21 hb) n) :
    cls (printedPointFoldLiteralEnd21 hb) n (onCycles (printedPointFoldChartChain21 hb) n
      (DiagonalDGA.reduceCycle (algebraMap k (P k I))
        (((MvPowerSeries.X i : P k I) ^ (1 : ℕ)) • z))) = 0 := by
  let C := printedPointFoldNativeEnd21 hb
  have hP : cls C n (((MvPowerSeries.X i : P k I) ^ (1 : ℕ)) • z) = 0 := by
    rw [map_smul,pow_one]
    exact printedPointFoldNativeVariableClass_zero21 hb i n (cls C n z)
  have hR := congrArg (DiagonalDGA.reduceH (algebraMap k (P k I)) C n) hP
  have hL := congrArg (onH (printedPointFoldChartChain21 hb) n) hR
  simpa only [DiagonalDGA.reduceH_cls,DiagonalClasses.onH_cls,map_zero] using hL

#print axioms printedPointFoldLiteralVariablePowerClass_zero21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
