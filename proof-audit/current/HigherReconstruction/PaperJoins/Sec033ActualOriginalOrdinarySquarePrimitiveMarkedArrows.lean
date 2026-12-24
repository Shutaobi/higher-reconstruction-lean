import HigherReconstruction.PaperJoins.Sec033ActualPrimitivePaperIsoPeriodElement
import HigherReconstruction.PaperJoins.Sec033ActualCanonicalNativeKoszulPeriodDG
import HigherReconstruction.HHBarCharResidualEven
import HigherReconstruction.HHBarCharResidualOdd

/-! The exact ordinaryPrimitive and squarePrimitive arrows used by
Prop3.1, now checked to carry the literal period of the actual residual
Koszul model to the literal period on the original primitive Endk.
This uses Small.into_period, actual signed paperIso, and the actual
toCorner projector formula. No relative comparison is inferred from
unmarked quasi-isomorphism alone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Residual.Layout
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary DiagonalDGA
open DiagonalPowerBoxes PointRecovery ExteriorCoordinates
open HigherReconstruction.Characteristic.Corner HigherReconstruction.Characteristic.Upper
open HigherReconstruction.Characteristic.K
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.Axis.Hyper
open HigherReconstruction.Characteristic.K.Axis.Residual.Small
open scoped Classical
universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
  [Fintype J] [CharZero k]
variable {b : I→P k I} {F : P k I} {T : Finset I} {y w : J→I}
variable {B : Blocks T b y w} (hb : Splits F b) (ad : Adapted T b)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4300

local notation "φ" => algebraMap k (R k I)
local notation "V" => B.primitive hb
local notation "vPeriod" => actualPeriodElement33 (literalProbePeriodicDG33 φ V)

private theorem primitivePeriodCornerValue33 (o : Option I) (L : Layout B o)
    (z : L.source.c.X 2) (hz : z.val=uPow k I 1 • (1:ordinary k I)) :
    ((L.toCorner ad).f.app 2 z).val.val = uPow k I 1 • B.project (fun _=>false) := by
  rw [L.formula,hz,mul_smul_comm,mul_one,smul_mul_assoc,B.idem]

section Even
variable (L : Layout B none)
local notation "a" => simple b y w none
local notation "rPeriod" => actualPeriodElement33 (KoszulModel.nativeActualPeriodicDG33 a false)

omit [CharZero k] in
private theorem ordinaryResidualPeriodValue33 :
    (rPeriod).val=uPow k (Rest (axes y w none)) 1 • (1:ordinary k (Rest (axes y w none))) := by
  have e := KoszulModel.nativeDegreeTwoUp_flat33 a false 0 (HExt.model a false).u
  change ((rPeriod).val,(0:ordinary k (Rest (axes y w none))))=
    (uPow k (Rest (axes y w none)) 1 • (1:ordinary k (Rest (axes y w none))),
      uPow k (Rest (axes y w none)) 1 • (0:ordinary k (Rest (axes y w none)))) at e
  exact congrArg Prod.fst e

theorem ordinaryPrimitive_periodElement33 :
    (L.ordinaryPrimitive ad hb).f.app 2 rPeriod=vPeriod := by
  apply ((B.paperIso hb ad).eq 2).injective
  change (B.paperIso hb ad).eq 2 (((B.paperIso hb ad).eq 2).symm
      ((L.toCorner ad).f.app 2 ((L.evenIso.eq 2) (L.fromOrdinary.eq 2 rPeriod)))) =
    (B.paperIso hb ad).eq 2 vPeriod
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [B.paperIso_periodElement33 hb ad]
  apply primitivePeriodCornerValue33 ad none L
  change (intoBody (axes y w none) a 2 rPeriod).val = _
  rw [into_period (axes y w none) a 1 (by decide : 2*1+0=(2:ℤ))
    (ordinaryAlgebra a).u rPeriod (ordinaryResidualPeriodValue33 (b:=b) (y:=y) (w:=w)),into_one]

def ordinaryPrimitiveMarked33 :
    ActualPeriodMarkedArrow33
      (⟨model a false,KoszulModel.nativeActualPeriodicDG33 a false⟩:ActualPeriodMarkedObject33 k)
      (⟨Upper.Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k) :=
  actualMarkedArrowOfPeriodElement33 _ _ (L.ordinaryPrimitive ad hb)
    (L.ordinaryPrimitive_quasi ad hb) (L.ordinaryPrimitive_periodElement33 hb ad)

end Even

section Odd
variable {i : I} (L : Layout B (some i)) {α : k} (h : α*α= -1)
local notation "a" => simple b y w (some i)
local notation "rPeriod" => actualPeriodElement33 (KoszulModel.nativeActualPeriodicDG33 a true)
local notation "Ires" => Rest (axes y w (some i))

omit [CharZero k] in
private theorem squareResidualPeriodValues33 :
    rPeriod.1.val=uPow k Ires 1 • (1:ordinary k Ires) ∧ rPeriod.2.val=0 := by
  have e := KoszulModel.nativeDegreeTwoUp_flat33 a true 0 (HExt.model a true).u
  change (rPeriod.1.val,rPeriod.2.val)=(uPow k Ires 1 • (1:ordinary k Ires), uPow k Ires 1 • (0:ordinary k Ires)) at e
  rw [smul_zero] at e
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem squarePrimitive_periodElement33 :
    (L.squarePrimitive h ad hb).f.app 2 rPeriod=vPeriod := by
  apply ((B.paperIso hb ad).eq 2).injective
  change (B.paperIso hb ad).eq 2 (((B.paperIso hb ad).eq 2).symm
      ((L.toCorner ad).f.app 2 ((L.oddIso h).eq 2 ((L.fromSquare h).eq 2 rPeriod)))) =
    (B.paperIso hb ad).eq 2 vPeriod
  rw [LinearEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Subtype.ext
  rw [B.paperIso_periodElement33 hb ad]
  apply primitivePeriodCornerValue33 ad (some i) L
  rw [L.odd_eval]
  change (intoBody (axes y w (some i)) a 2 rPeriod.1).val+
    (intoBody (axes y w (some i)) a 1 rPeriod.2).val*generator α i=_
  have hz := squareResidualPeriodValues33 (b:=b) (y:=y) (w:=w) (i:=i)
  have zeroPart : rPeriod.2=0 := Subtype.ext hz.2
  rw [into_period (axes y w (some i)) a 1 (by decide : 2*1+0=(2:ℤ))
    (ordinaryAlgebra a).u rPeriod.1 hz.1,into_one,zeroPart,map_zero,Submodule.coe_zero,zero_mul,add_zero]

def squarePrimitiveMarked33 :
    ActualPeriodMarkedArrow33
      (⟨model a true,KoszulModel.nativeActualPeriodicDG33 a true⟩:ActualPeriodMarkedObject33 k)
      (⟨Upper.Endk φ V,literalProbePeriodicDG33 φ V⟩:ActualPeriodMarkedObject33 k) :=
  actualMarkedArrowOfPeriodElement33 _ _ (L.squarePrimitive h ad hb)
    (L.squarePrimitive_quasi h ad hb) (L.squarePrimitive_periodElement33 hb ad h)

end Odd
#print axioms ordinaryPrimitive_periodElement33
#print axioms ordinaryPrimitiveMarked33
#print axioms squarePrimitive_periodElement33
#print axioms squarePrimitiveMarked33
end HigherReconstruction.Characteristic.K.Axis.Residual.Layout
