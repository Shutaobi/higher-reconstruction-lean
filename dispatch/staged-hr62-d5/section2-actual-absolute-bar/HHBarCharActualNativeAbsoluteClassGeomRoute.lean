import HigherReconstruction.HHBarCharActualNativeBeforeComposition
import HigherReconstruction.HHBarCharActualNativeDerivedBeforeSquare
import HigherReconstruction.DiagonalAbsoluteRHom

/-! Read the existing absolute geometric class before applying the
characteristic. Restriction of its actual resolved output is the
derived image of the same rho class of the strict operator. -/
noncomputable section
namespace HigherReconstruction.DiagonalOrdinary

open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalWeights DiagonalCurved DiagonalMixed DiagonalTower DiagonalRight
open DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
  {F : P k I} {b : I → P k I} (hb : Splits F b)
  (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))

theorem actualAbsoluteClass_derived_geometric_route (a : AbsoluteResult hb R U)
    (m : ℤ) (x : H (endComplex (embedPotential F)) m) :
    onH (before ((dgAlpha hb).resNat (augment hb)) U.J) m
      (onH (out (hochschildResolution hb R U)) m (a.equiv m x)) =
    onH ((dgAlpha hb).derived (evaluated (embed_split hb)) U) m
      (reduceH (constantMap k I) (maps (evaluated (embed_split hb)) R.J) m
        (onH (rho (embed_split hb) (DiagonalOrdinary.resolved hb R)) m x)) := by
  let α := dgAlpha hb
  let W := hochschildResolution hb R U
  let i := α.resNat (augment hb)
  let j := (DiagonalOrdinary.resolved hb R).unit
  let v := a.equiv m x
  let u := a.via.equiv m x
  have hcomp : W.unit.comp i = U.unit.comp (α.resNat j) := rfl
  calc
    _ = onH (before (W.unit.comp i) U.J) m v :=
      actualBefore_comp_onH i W.unit m v
    _ = onH (before (U.unit.comp (α.resNat j)) U.J) m v := by rw [hcomp]
    _ = onH (before (α.resNat j) U.J) m (onH (out U) m v) :=
      (actualBefore_comp_onH (α.resNat j) U.unit m v).symm
    _ = onH (before (α.resNat j) U.J) m
        (onH (α.derived R.J U) m (reduceH (constantMap k I) (maps R.J R.J) m u)) :=
      congrArg (onH (before (α.resNat j) U.J) m) (a.square m x)
    _ = onH (α.derived (evaluated (embed_split hb)) U) m
        (reduceH (constantMap k I) (maps (evaluated (embed_split hb)) R.J) m
          (onH (before j R.J) m u)) :=
      α.actualDerived_before_onH j U m u
    _ = _ := congrArg
      (fun z => onH (α.derived (evaluated (embed_split hb)) U) m
        (reduceH (constantMap k I) (maps (evaluated (embed_split hb)) R.J) m z))
      (a.via.realizes m x)

#print axioms actualAbsoluteClass_derived_geometric_route
end HigherReconstruction.DiagonalOrdinary
