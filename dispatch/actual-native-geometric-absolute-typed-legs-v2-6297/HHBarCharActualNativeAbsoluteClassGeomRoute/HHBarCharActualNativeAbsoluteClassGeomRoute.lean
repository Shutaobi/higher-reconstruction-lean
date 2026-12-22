import HigherReconstruction.HHBarCharActualNativeAbsoluteClassGeomLegs

/-! The old absolute class is read on precisely the same resolved
geometric route, with the fixed-object composition and derived
restriction already separated into their typed legs. -/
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
  let j := (DiagonalOrdinary.resolved hb R).unit
  let f := onH (before ((dgAlpha hb).resNat j) U.J) m
  exact (actualAbsoluteClass_before_out_geom hb R U m (a.equiv m x)).trans
    ((congrArg f (a.square m x)).trans (actualAbsoluteClass_before_derived_rho hb R U a m x))

#print axioms actualAbsoluteClass_derived_geometric_route
end HigherReconstruction.DiagonalOrdinary
