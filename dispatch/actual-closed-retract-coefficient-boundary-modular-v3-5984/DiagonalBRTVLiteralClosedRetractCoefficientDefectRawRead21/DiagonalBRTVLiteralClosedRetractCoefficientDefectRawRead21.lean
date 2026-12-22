import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientDefect21

/-! Coefficientwise scalar inclusion sends the fixed raw defect to
the original product minus its identity, with fixed matrix carriers. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} {I : Type v} [Field k]
variable {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
variable {Q T : Label F} {n : ℤ}
variable {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
variable {dT : LiteralTreeCoefficientFactor21 T.down L f}
variable {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

open scoped Classical in
theorem literalClosedRetractCoefficientDefectRaw_read21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r) :
    (literalClosedRetractCoefficientDefectRaw21 arrows).map (MvPowerSeries.map L.subtype) =
      raw (algebraMap k (MvPowerSeries I k)) r.proj.val *
        raw (algebraMap k (MvPowerSeries I k)) r.inc.val - 1 := by
  let φ := algebraMap L (MvPowerSeries I L)
  let ψ := algebraMap k (MvPowerSeries I k)
  let g := MvPowerSeries.map (σ:=I) L.subtype
  let q0 := literalTreeChosenFactorLabel21 dQ
  let t0 := literalTreeChosenFactorLabel21 dT
  let p0 : Matrix Q.down.size.idx T.down.size.idx (MvPowerSeries I L) :=
    raw φ (q:=t0) (r:=q0) (n:=(-n)) arrows.proj.val
  let i0 : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L) :=
    raw φ (q:=q0) (r:=t0) (n:=n) arrows.inc.val
  let unit : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) := 1
  have hp0 : p0.map g = raw ψ (q:=T) (r:=Q) (n:=(-n)) r.proj.val := arrows.proj_read
  have hi0 : i0.map g = raw ψ (q:=Q) (r:=T) (n:=n) r.inc.val := arrows.inc_read
  have hp : (p0 * i0).map g = raw ψ r.proj.val * raw ψ r.inc.val :=
    LiteralTreeCoefficientFactor21.mapProduct_read21 hp0 hi0
  have h1 : unit.map g = (1 : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I k)) := by
    ext i j : 1
    by_cases hij : i=j <;> simp [unit,Matrix.map_apply,Matrix.one_apply,hij]
  have hraw : literalClosedRetractCoefficientDefectRaw21 arrows = p0 * i0 - unit := by
    dsimp only [literalClosedRetractCoefficientDefectRaw21,literalClosedRetractCoefficientDefect21,
      p0,i0,unit]
    rw [literalMatrixRaw_sub31,entry_mul,entry_id]
  calc
    _ = (p0 * i0 - unit).map g :=
      congrArg (fun M : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L) => M.map g) hraw
    _ = (p0 * i0).map g - unit.map g :=
      Matrix.ext fun i j => map_sub g ((p0 * i0) i j) (unit i j)
    _ = _ := by rw [hp,h1]

#print axioms literalClosedRetractCoefficientDefectRaw_read21

end HigherReconstruction.PointRecovery.Morita.Z2
end
