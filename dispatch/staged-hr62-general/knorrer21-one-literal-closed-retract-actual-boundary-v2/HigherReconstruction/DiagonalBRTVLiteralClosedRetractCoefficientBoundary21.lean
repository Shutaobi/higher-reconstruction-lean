import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientArrows21
import HigherReconstruction.DiagonalBRTVLiteralFunctionalBoundary21

/-! For one specified retract use its two already descended closed
arrows. Reflect only the single degree-minus-one linear boundary,
without requiring multiplicativity of the coefficient projection. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}

private abbrev retractCoeffBoundaryTable21 (k : Type u) [Field k]
    (F : MvPowerSeries I k) := (literal (algebraMap k (MvPowerSeries I k)) F).dg

theorem literalClosedRetractCoefficientBoundary21
    {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
    {dT : LiteralTreeCoefficientFactor21 T.down L f}
    {r : (retractCoeffBoundaryTable21 k F).FiniteClosedGradedRetract21 Q T n}
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    ∃ h : ((retractCoeffBoundaryTable21 L f.val).hom
      (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dQ)).X (-1),
      ((retractCoeffBoundaryTable21 L f.val).hom
        (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dQ)).d (-1) h =
      (retractCoeffBoundaryTable21 L f.val).m (neg_add_cancel n) arrows.proj.val arrows.inc.val -
        (retractCoeffBoundaryTable21 L f.val).id (literalTreeChosenFactorLabel21 dQ) := by
  classical
  letI : Algebra L k := L.subtype.toAlgebra
  let φ := algebraMap L (MvPowerSeries I L)
  let ψ := algebraMap k (MvPowerSeries I k)
  let g := MvPowerSeries.map (σ:=I) L.subtype
  let q0 := literalTreeChosenFactorLabel21 dQ
  let t0 := literalTreeChosenFactorLabel21 dT
  let C := retractCoeffBoundaryTable21 L f.val
  let z : (C.hom q0 q0).X 0 := C.m (neg_add_cancel n) arrows.proj.val arrows.inc.val - C.id q0
  let p0 : Matrix Q.down.size.idx T.down.size.idx (MvPowerSeries I L) :=
    raw φ (q:=t0) (r:=q0) (n:=(-n)) arrows.proj.val
  let i0 : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
    raw φ (q:=q0) (r:=t0) (n:=n) arrows.inc.val
  let w0 : Q.down.size.entries Q.down.size (MvPowerSeries I k) (-1) :=
    literalMatrixToSlot31 ψ Q Q (-1) r.homotopy
  let w : q0.down.size.entries q0.down.size (MvPowerSeries I k) (-1) := w0
  have hw : w0.val = raw ψ (q:=Q) (r:=Q) (n:=(-1)) r.homotopy :=
    literalMatrixToSlot_val31 ψ Q Q (-1) r.homotopy
  have hp0 : p0.map g = raw ψ (q:=T) (r:=Q) (n:=(-n)) r.proj.val := arrows.proj_read
  have hi0 : i0.map g = raw ψ (q:=Q) (r:=T) (n:=n) r.inc.val := arrows.inc_read
  have hp : (p0 * i0).map g = raw ψ r.proj.val * raw ψ r.inc.val :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 hp0 hi0
  let unit : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) := 1
  have h1 : unit.map g = (1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k)) := by
    ext i j : 1
    by_cases hij : i=j <;> simp [unit,Matrix.map_apply,Matrix.one_apply,hij]
  have hraw : (show Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) from
      raw φ (q:=q0) (r:=q0) (n:=0) z) = p0 * i0 - unit := by
    dsimp only [z,p0,i0,unit]
    rw [literalMatrixRaw_sub31,entry_mul,entry_id]
  have hz : (raw φ (q:=q0) (r:=q0) (n:=0) z).map g =
      raw ψ r.proj.val * raw ψ r.inc.val - 1 := by
    calc
      _ = (p0 * i0 - unit).map g :=
        congrArg (fun M : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) => M.map g) hraw
      _ = (p0 * i0).map g - unit.map g :=
        Matrix.ext fun i j => map_sub g ((p0 * i0) i j) (unit i j)
      _ = _ := by rw [hp,h1]
  have hD : dQ.D.map g * w0.val - twist (-1) (w0.val * dQ.D.map g) =
      (raw φ (q:=q0) (r:=q0) (n:=0) z).map g := by
    rw [dQ.read,hw,hz]
    exact (literalClosedGradedRetractRows_valid21 ψ r).retractBoundary
  exact literalFunctionalBoundary_reflect21 (k:=L) (K:=k) (I:=I) (F:=f.val)
    q0 q0 (-1) z w hD

#print axioms literalClosedRetractCoefficientBoundary21
end HigherReconstruction.PointRecovery.Morita.Z2
end
