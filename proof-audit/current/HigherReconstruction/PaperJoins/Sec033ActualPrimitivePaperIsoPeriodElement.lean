import HigherReconstruction.PaperJoins.Sec033ActualLiteralUpperEndkCanonicalPeriod
import HigherReconstruction.HHBarCharHyperChoice

/-! The exact paperIso used by the original primitive reduction carries
the literal u·id to u times the very E11 projector. This checks the
signed E22-to-E11 convention change; at degree two its sign is trivial,
not assumed from an arbitrary unmarked dg isomorphism. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Hyper.Blocks
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary DiagonalDGA
open DiagonalPowerBoxes PointRecovery ExteriorCoordinates
open HigherReconstruction.Characteristic.Corner
open HigherReconstruction.Characteristic.Upper
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [CharZero k]
variable {b : I→P k I} {F : P k I} {T : Finset I} {y w : J→I}
variable (B : Blocks T b y w) (hb : Splits F b) (ad : Adapted T b)
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

local notation "φ" => algebraMap k (R k I)
local notation "V" => B.primitive hb

theorem primitiveIso_periodElement33 :
    ((B.primitiveIso hb ad).eq 2
      (actualPeriodElement33 (literalProbePeriodicDG33 φ V))).val.val =
      uPow k I 1 • B.project (fun _=>true) := by
  apply LinearMap.ext
  intro z
  let x := actualPeriodElement33 (literalProbePeriodicDG33 φ V)
  change ((B.ordinarySplit hb).spread.app 2 x).val z =
    (uPow k I 1 • B.project (fun _=>true)) z
  rw [Upper.Retract.spread_value,literalProbePeriodElement_apply33,map_smul,LinearMap.smul_apply,
    ←Upper.Retract.proj_value,B.ordinary_proj]
  rfl

theorem standardChoice_periodValue33 (s r : J→Bool)
    (x : (B.ordinaryP ad r).algebra.c.X 2) (hx : x.val.val=uPow k I 1 • B.project r) :
    ((B.standardChoice ad s r).eq 2 x).val.val=uPow k I 1 • B.project s := by
  let E := (B.link ad s r).image (MatrixBar.incl ad)
  change (E.bij 2 x).val.val=_
  rw [E.bij_apply]
  have signEq : twist (E.a*2) (E.bare 2 x)=E.bare 2 x := by
    unfold twist
    rw [if_pos (by omega)]
  rw [signEq,E.raw]
  change E.l.val * x.val.val * E.r.val=uPow k I 1 • B.project s
  rw [hx,mul_smul_comm,smul_mul_assoc]
  have hq : E.l.val*B.project r=E.l.val := congrArg Subtype.val E.lq
  have hp : E.l.val*E.r.val=B.project s := congrArg Subtype.val E.lr
  rw [hq,hp]

theorem paperIso_periodElement33 :
    ((B.paperIso hb ad).eq 2
      (actualPeriodElement33 (literalProbePeriodicDG33 φ V))).val.val =
      uPow k I 1 • B.project (fun _=>false) := by
  change ((B.standardChoice ad (fun _=>false) (fun _=>true)).eq 2
      ((B.primitiveIso hb ad).eq 2 (actualPeriodElement33 (literalProbePeriodicDG33 φ V)))).val.val=_
  exact B.standardChoice_periodValue33 ad _ _ _ (B.primitiveIso_periodElement33 hb ad)

#print axioms primitiveIso_periodElement33
#print axioms standardChoice_periodValue33
#print axioms paperIso_periodElement33
end HigherReconstruction.Characteristic.K.Axis.Hyper.Blocks
