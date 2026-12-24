import HigherReconstruction.PaperJoins.Sec033ActualMarkedPacketSourceUnitalScalar
import HigherReconstruction.PeifferCountReadClasses

/-! Construct the original countable-field Packet on one actual common
minimal source and the two specified physical Arrow readings. Inverse
matrices are extracted from the very same two cohomology maps. No
HasMap existential is allowed to replace either relative Arrow. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open Characteristic.Unfold
open scoped Classical
variable {k I B : Type*} [Field k] [Fintype I] [DecidableEq I]
    [Fintype B] [DecidableEq B] {J : ℤ→Type} [∀ n,Fintype (J n)] {d : Bool}
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

theorem Reverse.actual_readings_bijective33 (a : I→P k I)
    (m : Ops k (Sigma J)) (hm : Small.Minimal (susp J) m)
    (L : KoszulModel.Arrow a d (susp J) m) (n : ℤ) :
    Function.Bijective ((Reverse.equation L hm).onClasses hm n) := by
  have q := (L.bijective n).comp (Reverse.source_bij (k:=k) (J:=J) n)
  have h : L.onClasses n ∘ Reverse.source (k:=k) (J:=J) n =
      (Reverse.equation L hm).onClasses hm n :=
    funext (Reverse.classes L hm n)
  rw [h] at q
  exact q

theorem actualStrictCommonPacketOfTwoArrows33
    (g : Sigma J→ℤ) (hg : g=susp J)
    (m : Ops k (Sigma J)) (hm : Small.Minimal g m)
    (sigma : ℤ→Sigma J→Sigma J) (u : Sigma J)
    (hmu : Unital g u m) (hmp : MarkedSourceRows33 sigma m)
    (f : P k I) (f' : P k B) (a : I→P k I) (b : B→P k B)
    (sp : Splits f a) (sq : Splits f' b) (da : HExt.Deep a) (db : HExt.Deep b)
    (L : KoszulModel.Arrow a d g m) (R : KoszulModel.Arrow b d g m)
    (lp : MarkedActualOutRows33 sigma (Reverse.readings L))
    (rp : MarkedActualOutRows33 sigma (Reverse.readings R))
    (lu : ActualOutStrict33 u (Reverse.readings L))
    (ru : ActualOutStrict33 u (Reverse.readings R)) :
    ∃ D : Packet k I B d J,
      D.m=m ∧ D.left.f=f ∧ D.left.b=a ∧ D.right.f=f' ∧ D.right.b=b ∧
      D.left.out=Reverse.readings L ∧ D.right.out=Reverse.readings R ∧
      D.Valid ∧ D.StrictPeriodMarked33 sigma u := by
  subst g
  let t := Reverse.equation L hm
  let s := Reverse.equation R hm
  obtain ⟨NL,hNL⟩ := (t.quasi_iff hm da.clean).mp
    (fun n=>Reverse.actual_readings_bijective33 a m hm L n)
  obtain ⟨NR,hNR⟩ := (s.quasi_iff hm db.clean).mp
    (fun n=>Reverse.actual_readings_bijective33 b m hm R n)
  let DL : SideData k I d J := ⟨f,a,Reverse.readings L,NL⟩
  let DR : SideData k B d J := ⟨f',b,Reverse.readings R,NR⟩
  let D : Packet k I B d J := ⟨m,DL,DR⟩
  have valid : D.Valid :=
    ⟨hm,⟨sp,da,t,hNL⟩,⟨sq,db,s,hNR⟩⟩
  have marked : D.StrictPeriodMarked33 sigma u :=
    ⟨⟨hmp,lp,rp,lu,ru⟩,hmu⟩
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl,rfl,valid,marked⟩

#print axioms Reverse.actual_readings_bijective33
#print axioms actualStrictCommonPacketOfTwoArrows33
end HigherReconstruction.ContactDescent.Small.Bridge
