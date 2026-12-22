import HigherReconstruction.DiagonalBRTVLiteralClosedRetractChosenHomotopy21

/-! Assemble the three already available coefficient reads of one actual
closed retract, keeping the chosen degree-minus-one homotopy. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open ContactDescent.Small
universe u v
variable {k : Type u} {I : Type v} [Field k]
  {F : MvPowerSeries I k} {L : Subfield k} {f : LiteralTreeLiftedPotential21 F L}
  {Q T : Label F} {n : ℤ}
  (dQ : LiteralTreeCoefficientFactor21 Q.down L f)
  (dT : LiteralTreeCoefficientFactor21 T.down L f)
  (r : (literalCoeffRetractTable21 k F).FiniteClosedGradedRetract21 Q T n)

local notation "ψ" => algebraMap k (MvPowerSeries I k)
local notation "φ" => algebraMap L (MvPowerSeries I L)
local notation "g" => MvPowerSeries.map (σ:=I) L.subtype

theorem literalClosedRetractCoefficient_of_fixedReads21
    (i : Matrix T.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (p : Matrix Q.down.size.idx T.down.size.idx (MvPowerSeries I L))
    (h : Matrix Q.down.size.idx Q.down.size.idx (MvPowerSeries I L))
    (hi : i.map g = raw ψ (q:=Q) (r:=T) (n:=n) r.inc.val)
    (hp : p.map g = raw ψ (q:=T) (r:=Q) (n:=(-n)) r.proj.val)
    (hh : h.map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) r.homotopy) :
    ∃ s : (literalCoeffRetractTable21 L f.val).FiniteClosedGradedRetract21
        (literalTreeChosenFactorLabel21 dQ) (literalTreeChosenFactorLabel21 dT) n,
      (raw φ s.inc.val).map g = raw ψ (q:=Q) (r:=T) (n:=n) r.inc.val ∧
      (raw φ s.proj.val).map g = raw ψ (q:=T) (r:=Q) (n:=(-n)) r.proj.val ∧
      (raw φ s.homotopy).map g = raw ψ (q:=Q) (r:=Q) (n:=(-1)) r.homotopy := by
  let rows : LiteralSignedRetractRows21 (MvPowerSeries I L) Q.down.size T.down.size :=
    ⟨dQ.D,dT.D,i,p,h⟩
  have hr : rows.changeCoeffs21 g = literalClosedGradedRetractRows21 ψ r := by
    unfold rows LiteralSignedRetractRows21.changeCoeffs21 literalClosedGradedRetractRows21
    rw [dQ.read,dT.read,hi,hp,hh]
  have hv : rows.Valid f.val n := by
    apply LiteralSignedRetractRows21.valid_of_changeCoeffs21 g (series_injective L.subtype)
    rw [hr,f.property]
    exact literalClosedGradedRetractRows_valid21 ψ r
  let arrows := literalClosedRetractCoefficientArrows21 dQ dT r rows hr hv
  obtain ⟨s,hsi,hsp,hsh⟩ :=
    literalClosedRetractCoefficient_extractChosenHomotopy21 arrows h hh
  refine ⟨s,?_,?_,hsh⟩
  · rw [hsi]
    exact arrows.inc_read
  · rw [hsp]
    exact arrows.proj_read

#print axioms literalClosedRetractCoefficient_of_fixedReads21
end HigherReconstruction.PointRecovery.Morita.Z2
end
