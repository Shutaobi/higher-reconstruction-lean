import HigherReconstruction.DiagonalSignedMono
import Mathlib.Algebra.Module.ULift

/-! Actual one-object Hochschild groups and degree-zero classes:
the existing signed Walk/coderivation equivalence, not a supplied
abstract vector space or class map. The additional universe does not
alter any group, cycle or operation. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch
universe u v s
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
    {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
open MonoObject (strictUnit)
set_option maxHeartbeats 700000
set_option maxRecDepth 4400
set_option synthInstance.maxHeartbeats 145000

def actualSignedWalkValues31 : Hoch.Values.{u,max u v s} k where
  X p := ULift.{s} (D.bar.HH p)
  add _ := inferInstance
  mod _ := inferInstance
  one := ULift.up.{s} (D.bar.cls (-1) (toBar N (zeroUp (Walk.Cycle.fromCenter (strictUnit U)))))
  bracket p q x y := ULift.up.{s} (D.bar.bracket p q x.down y.down)

def actualSignedWalkModel31 : Hoch.Model.{u,max u v,0,s} B where
  groups := actualSignedWalkValues31.{u,v,s} N
  cls c := ULift.up.{s} (D.bar.cls (-1) (toBar N (zeroUp c)))
  onto a := by
    obtain ⟨z,hz⟩ := D.bar.cls_surjective (-1) a.down
    refine ⟨zeroDown (toWalk N z),?_⟩
    apply ULift.ext
    change D.bar.cls (-1) (toBar N (toWalk N z)) = a.down
    exact (congrArg (D.bar.cls (-1)) ((cycles N (-1)).right_inv z)).trans hz
  exactness c d :=
    ⟨fun h => (degree_zero N c d).mp (congrArg (fun a : ULift.{s} (D.bar.HH (-1)) => a.down) h),
      fun h => congrArg ULift.up.{s} ((degree_zero N c d).mpr h)⟩

#print axioms actualSignedWalkValues31
#print axioms actualSignedWalkModel31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
