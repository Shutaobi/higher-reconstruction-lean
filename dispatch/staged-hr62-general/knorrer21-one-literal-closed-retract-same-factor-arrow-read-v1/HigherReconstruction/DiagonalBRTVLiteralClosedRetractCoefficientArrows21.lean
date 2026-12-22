import HigherReconstruction.DiagonalBRTVLiteralSignedRetractRowsRead21
import HigherReconstruction.DiagonalBRTVLiteralTreeCoefficientFactor21

/-! For one specified literal retract, retain just its two original
closed arrows over the already chosen coefficient factors of its two
labels. No homotopy or other branch of a tree is reconstructed here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]

private abbrev retractCoefficientArrowTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

private def retractCoefficientClosedOfSlot21 {F : MvPowerSeries I k}
    (Q T : Label F) (n : ℤ) (x : Q.down.size.entries T.down.size (MvPowerSeries I k) n)
    (hx : T.down.D * x.val - twist n (x.val * Q.down.D) = 0) :
    (retractCoefficientArrowTable21 k F).ZMap Q T n := by
  refine ⟨literalMatrixFromSlot31 (algebraMap k (MvPowerSeries I k)) Q T n x,?_⟩
  apply literalMatrixRaw_injective31 (algebraMap k (MvPowerSeries I k)) Q T (n+1)
  simpa only [entry_d,literalMatrixFromSlot_raw31,literalMatrixRaw_zero31] using hx

variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}

abbrev literalTreeChosenFactorLabel21 {X : Factor (MvPowerSeries I k) F}
    (d : LiteralTreeCoefficientFactor21 X L f) : Label f.val :=
  ULift.up d.factor21

structure LiteralClosedRetractCoefficientArrows21
    (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (dT : LiteralTreeCoefficientFactor21 T.down L f)
    (r : (retractCoefficientArrowTable21 k F).FiniteClosedGradedRetract21 Q T n) where
  inc : (retractCoefficientArrowTable21 L f.val).ZMap
    (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) n
  proj : (retractCoefficientArrowTable21 L f.val).ZMap
    (literalTreeChosenFactorLabel21 dT) (literalTreeChosenFactorLabel21 dQ) (-n)
  inc_read : (raw (algebraMap L (MvPowerSeries I L)) inc.val).map
    (MvPowerSeries.map L.subtype) = raw (algebraMap k (MvPowerSeries I k)) r.inc.val
  proj_read : (raw (algebraMap L (MvPowerSeries I L)) proj.val).map
    (MvPowerSeries.map L.subtype) = raw (algebraMap k (MvPowerSeries I k)) r.proj.val

def literalClosedRetractCoefficientArrows21
    (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
    (dT : LiteralTreeCoefficientFactor21 T.down L f)
    (r : (retractCoefficientArrowTable21 k F).FiniteClosedGradedRetract21 Q T n)
    (rows : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size)
    (read : rows.changeCoeffs21 (MvPowerSeries.map L.subtype) =
      literalClosedGradedRetractRows21 (algebraMap k (MvPowerSeries I k)) r)
    (hv : rows.Valid f.val n) : LiteralClosedRetractCoefficientArrows21 dQ dT r := by
  let R := LiteralSignedRetractRows21 (MvPowerSeries I k) Q.down.size T.down.size
  have hQ : dQ.D = rows.leftD :=
    LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
      (dQ.read.trans (congrArg (fun x : R => x.leftD) read).symm)
  have hT : dT.D = rows.rightD :=
    LiteralTreeCoefficientFactor21.matrixCoefficient_injective21 (L:=L)
      (dT.read.trans (congrArg (fun x : R => x.rightD) read).symm)
  let q0 := literalTreeChosenFactorLabel21 dQ
  let t0 := literalTreeChosenFactorLabel21 dT
  let i0 : q0.down.size.entries t0.down.size (MvPowerSeries I L) n :=
    ⟨rows.inc,hv.incGrade⟩
  let p0 : t0.down.size.entries q0.down.size (MvPowerSeries I L) (-n) :=
    ⟨rows.proj,hv.projGrade⟩
  have hi : t0.down.D * i0.val - twist n (i0.val * q0.down.D) = 0 := by
    change dT.D * rows.inc - twist n (rows.inc * dQ.D) = 0
    rw [hT,hQ]
    exact hv.incClosed
  have hp : q0.down.D * p0.val - twist (-n) (p0.val * t0.down.D) = 0 := by
    change dQ.D * rows.proj - twist (-n) (rows.proj * dT.D) = 0
    rw [hQ,hT]
    exact hv.projClosed
  refine ⟨retractCoefficientClosedOfSlot21 q0 t0 n i0 hi,
    retractCoefficientClosedOfSlot21 t0 q0 (-n) p0 hp,?_,?_⟩
  · change (raw (algebraMap L (MvPowerSeries I L))
      (literalMatrixFromSlot31 (algebraMap L (MvPowerSeries I L)) q0 t0 n i0)).map
        (MvPowerSeries.map L.subtype) = _
    rw [literalMatrixFromSlot_raw31]
    exact congrArg (fun x : R => x.inc) read
  · change (raw (algebraMap L (MvPowerSeries I L))
      (literalMatrixFromSlot31 (algebraMap L (MvPowerSeries I L)) t0 q0 (-n) p0)).map
        (MvPowerSeries.map L.subtype) = _
    rw [literalMatrixFromSlot_raw31]
    exact congrArg (fun x : R => x.proj) read

#print axioms literalTreeChosenFactorLabel21
#print axioms literalClosedRetractCoefficientArrows21
end HigherReconstruction.PointRecovery.Morita.Z2
end
