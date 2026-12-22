import HigherReconstruction.DiagonalPointSlice
import HigherReconstruction.DiagonalPointHZeroMap
import HigherReconstruction.HHBarCharHyperCorner
import HigherReconstruction.HHBarCharImage
import HigherReconstruction.DiagonalJetSample

/-!
# Faithful matrix reduction of the actual degree-zero idempotent corner
-/
noncomputable section
namespace HigherReconstruction.PointRecovery.Corner
open CompletedDiagonalOperators DiagonalWeights DiagonalMixed DiagonalExterior
open ExteriorFiniteBasis FormalDiagonalHessian KoszulExteriorCone
universe u v
variable {A : Type u} [CommRing A] {I : Type v} [DecidableEq I]
set_option maxHeartbeats 460000
set_option synthInstance.maxHeartbeats 100000
open MvPowerSeries FormalSeriesPartial CompletedDiagonalSpecialization DiagonalOrdinary
open Characteristic.K.Axis.MatrixBar
variable {k : Type u} [Field k] [Fintype I] {b : I → P k I} {s : Option I} {U : Set I}
open Characteristic.K.Axis.Hyper
universe w
variable {J : Type w} {T : Finset I} {y w : J → I} {x : ordinary k I}
open Characteristic.K Characteristic.K.Axis DiagonalDGA DiagonalClasses DiagonalTower
variable [Fintype J] [CharZero k] (B : Blocks T b y w)
    (ad : Adapted T b) (d : Shape s (Set.range w) b)
local notation "PR" => (B.ordinaryP ad (fun _ => true))
local notation "CP" => (Characteristic.Corner.Idem.algebra PR)
local notation "ZP" => (cycles (DiagonalDGA.Algebra.c CP) 0)
local notation "HP" => (H0 (CP))
set_option maxHeartbeats 1150000
set_option maxRecDepth 4800

def readK (hc : Clean T b) : H (ordinaryK b) 0 →+ End k I where
  toFun := Quotient.lift (fun x => small k I x.val.val)
    (fun x y h => same_small hc x y (Quotient.sound h))
  map_zero' := map_zero (small k I)
  map_add' x y := by
    induction x using Quotient.inductionOn with | _ x =>
    induction y using Quotient.inductionOn with | _ y =>
    exact map_add (small k I) x.val.val y.val.val

omit [CharZero k] [Fintype J] in
theorem readK_inj (hc : Clean T b) : Function.Injective (readK hc) := by
  intro x y
  obtain ⟨x,rfl⟩ := (exacts (ordinaryK b) 0).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (exacts (ordinaryK b) 0).mkQ_surjective y
  exact class_at_origin x y

def readH (d : Shape s (Set.range w) b) : HP →+ End k I :=
  (readK (T:=T) (b:=b) ⟨ad,d.clean⟩).comp (onH (PR).embed 0).toAddMonoidHom

theorem read_rep (z : ZP) : readH B ad d (H0.represent (CP) z) = small k I z.val.val.val := rfl

theorem read_inj : Function.Injective (readH B ad d) := by
  intro X Y h
  have e := readK_inj (T:=T) (b:=b) ⟨ad,d.clean⟩ h
  obtain ⟨x,rfl⟩ := H0.onto (CP) X
  obtain ⟨y,rfl⟩ := H0.onto (CP) Y
  have t := congrArg (onH (PR).project 0) e
  change onH (PR).project 0 (onH (PR).embed 0 (cls (PR).c 0 x)) =
    onH (PR).project 0 (onH (PR).embed 0 (cls (PR).c 0 y)) at t
  rw [onH_cls,onH_cls,onH_cls,onH_cls] at t
  have r (a : ZP) : onCycles (PR).project 0 (onCycles (PR).embed 0 a) = a :=
    Subtype.ext ((PR).retract a.val)
  rw [r,r] at t
  exact t

theorem read_mul (X Y : HP) :
    readH B ad d (X*Y) = readH B ad d X * readH B ad d Y := by
  obtain ⟨x,rfl⟩ := H0.onto (CP) X
  obtain ⟨y,rfl⟩ := H0.onto (CP) Y
  rw [H0.product,read_rep,read_rep,read_rep]
  exact map_mul (small k I) _ _

theorem read_one : readH B ad d 1 = small k I (proj B) := rfl

theorem read_base (a : k) :
    readH B ad d (H0.base (CP) a) = algebraMap k (Periodic k) a • small k I (proj B) := by
  change readH B ad d (a • (1 : HP)) = _
  rw [H0.unit,← map_smul,read_rep]
  exact FirstJet.small_factor a (proj B)

theorem read_slice (X : HP) : Slice s (Set.range w) (readH B ad d X) := by
  obtain ⟨x,rfl⟩ := H0.onto (CP) X
  rw [read_rep]
  exact actual_slice B d x.val.val.property
    (congrArg (fun q : (CP).c.X 1 => q.val.val) x.property)
    (congrArg Subtype.val x.val.property.1)

#print axioms read_inj
#print axioms read_mul
#print axioms read_base
#print axioms read_slice
end HigherReconstruction.PointRecovery.Corner
end
