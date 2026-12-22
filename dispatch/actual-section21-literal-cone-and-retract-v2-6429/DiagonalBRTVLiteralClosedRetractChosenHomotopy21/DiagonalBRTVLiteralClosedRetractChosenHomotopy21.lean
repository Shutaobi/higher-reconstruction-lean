import HigherReconstruction.DiagonalBRTVLiteralClosedRetractCoefficientDefect21

/-! A selected degree-minus-one primitive descends without replacing
it by some other boundary witness. Its given coefficient matrix is
used in the same native retract with the same two lifted arrows. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {Q T : Label F} {n : ℤ}
  {dQ : LiteralTreeCoefficientFactor21 Q.down L f}
  {dT : LiteralTreeCoefficientFactor21 T.down L f}
  {r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n}

theorem literalClosedRetractCoefficient_extractChosenHomotopy21
    (arrows : LiteralClosedRetractCoefficientArrows21 dQ dT r)
    (x : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hx : x.map (MvPowerSeries.map L.subtype) =
      raw (algebraMap k (MvPowerSeries I k)) (q:=Q) (r:=Q) (n:=(-1)) r.homotopy) :
    ∃ small : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21
        (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) n,
      small.inc = arrows.inc ∧ small.proj = arrows.proj ∧
      (raw (algebraMap L (MvPowerSeries I L)) small.homotopy).map
        (MvPowerSeries.map L.subtype) =
      raw (algebraMap k (MvPowerSeries I k)) (q:=Q) (r:=Q) (n:=(-1)) r.homotopy := by
  classical
  let φ := algebraMap L (MvPowerSeries I L)
  let ψ := algebraMap k (MvPowerSeries I k)
  let g := MvPowerSeries.map (σ:=I) L.subtype
  let q₀ := literalTreeChosenFactorLabel21 dQ
  let t₀ := literalTreeChosenFactorLabel21 dT
  let rows : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size :=
    ⟨dQ.D,dT.D,raw φ (q:=q₀) (r:=t₀) (n:=n) arrows.inc.val,
      raw φ (q:=t₀) (r:=q₀) (n:=(-n)) arrows.proj.val,x⟩
  have hrows : rows.changeCoeffs21 g = literalClosedGradedRetractRows21 ψ r := by
    unfold rows LiteralSignedRetractRows21.changeCoeffs21 literalClosedGradedRetractRows21
    rw [dQ.read,dT.read,arrows.inc_read,arrows.proj_read,hx]
  have hv : rows.Valid f.val n := by
    apply LiteralSignedRetractRows21.valid_of_changeCoeffs21 g (series_injective L.subtype)
    rw [hrows,f.property]
    exact literalClosedGradedRetractRows_valid21 ψ r
  let slot : q₀.down.size.entries q₀.down.size (MvPowerSeries I L) (-1) :=
    ⟨x,hv.homotopyGrade⟩
  let h := literalMatrixFromSlot31 φ q₀ q₀ (-1) slot
  have hh : raw φ (q:=q₀) (r:=q₀) (n:=(-1)) h = x :=
    literalMatrixFromSlot_raw31 φ q₀ q₀ (-1) slot
  have hdefect : literalClosedRetractCoefficientDefectRaw21 arrows = rows.proj * rows.inc - 1 := by
    unfold literalClosedRetractCoefficientDefectRaw21 literalClosedRetractCoefficientDefect21
    rw [literalMatrixRaw_sub31,entry_mul,entry_id]
  have hsigned : dQ.D * x - twist (-1) (x * dQ.D) =
      literalClosedRetractCoefficientDefectRaw21 arrows :=
    hv.retractBoundary.trans hdefect.symm
  have heq : ((literalCoeffRetractTable21 L f.val).hom q₀ q₀).d (-1) h =
      literalClosedRetractCoefficientDefect21 arrows := by
    apply literalMatrixRaw_injective31 φ q₀ q₀ ((-1 : ℤ) + 1)
    have hraw := entry_d φ h
    rw [hh] at hraw
    exact hraw.trans hsigned
  let small : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21 q₀ t₀ n :=
    ⟨arrows.inc,arrows.proj,h,heq⟩
  refine ⟨small,rfl,rfl,?_⟩
  have hChosen : raw φ (q:=q₀) (r:=q₀) (n:=(-1)) small.homotopy = x := hh
  exact (congrArg (fun a : Matrix Q.down.size.idx Q.down.size.idx
    (MvPowerSeries I L) => a.map g) hChosen).trans hx

#print axioms literalClosedRetractCoefficient_extractChosenHomotopy21
end HigherReconstruction.PointRecovery.Morita.Z2
end
