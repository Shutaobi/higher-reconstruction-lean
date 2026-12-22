import HigherReconstruction.HHBarCharActualNativeDerivedBeforeSquare
import HigherReconstruction.DiagonalAbsoluteRHom

/-! The two exact legs of the original geometric resolved route,
proved separately at their actual carriers. -/
noncomputable section
namespace HigherReconstruction.DiagonalOrdinary

open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open DiagonalWeights DiagonalCurved DiagonalMixed DiagonalTower DiagonalRight
open DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [CharZero k]
  {F : P k I} {b : I → P k I} (hb : Splits F b)
  (R : Resolution (asL hb)) (U : Resolution ((dgAlpha hb).res R.J))

theorem actualAbsoluteClass_before_out_geom
    (m : ℤ) (z : H (maps U.J U.J) m) :
    onH (before ((dgAlpha hb).resNat (augment hb)) U.J) m
      (onH (out (hochschildResolution hb R U)) m z) =
    onH (before ((dgAlpha hb).resNat (DiagonalOrdinary.resolved hb R).unit) U.J) m
      (onH (out U) m z) := by
  obtain ⟨z,rfl⟩ := (exacts (maps U.J U.J) m).mkQ_surjective z
  simp only [onH_cls]
  apply congrArg (cls (maps ((dgAlpha hb).res (evaluated (embed_split hb))) U.J) m)
  apply Subtype.ext
  apply graded_ext
  intro X q t e y
  cases X
  rfl

theorem actualAbsoluteClass_before_derived_rho (a : AbsoluteResult hb R U)
    (m : ℤ) (x : H (endComplex (embedPotential F)) m) :
    onH (before ((dgAlpha hb).resNat (DiagonalOrdinary.resolved hb R).unit) U.J) m
      (onH ((dgAlpha hb).derived R.J U) m
        (reduceH (constantMap k I) (maps R.J R.J) m (a.via.equiv m x))) =
    onH ((dgAlpha hb).derived (evaluated (embed_split hb)) U) m
      (reduceH (constantMap k I) (maps (evaluated (embed_split hb)) R.J) m
        (onH (rho (embed_split hb) (DiagonalOrdinary.resolved hb R)) m x)) := by
  let L := evaluated (embed_split hb)
  let j := (DiagonalOrdinary.resolved hb R).unit
  calc
    _ = onH ((dgAlpha hb).derived L U) m
        (reduceH (constantMap k I) (maps L R.J) m (onH (before j R.J) m (a.via.equiv m x))) :=
      (dgAlpha hb).actualDerived_before_onH (M₀ := L) (M₁ := R.J) (J := R.J)
        j U m (a.via.equiv m x)
    _ = _ := congrArg
      (fun z : H (maps L R.J) m => onH ((dgAlpha hb).derived L U) m
        (reduceH (constantMap k I) (maps L R.J) m z))
      (a.via.realizes m x)

#print axioms actualAbsoluteClass_before_out_geom
#print axioms actualAbsoluteClass_before_derived_rho
end HigherReconstruction.DiagonalOrdinary
