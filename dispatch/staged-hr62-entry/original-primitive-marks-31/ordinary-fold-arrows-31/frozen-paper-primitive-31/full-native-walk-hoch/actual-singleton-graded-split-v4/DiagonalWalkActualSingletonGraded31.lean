import HigherReconstruction.DiagonalWalkActualSingletonGradedFields31

/-! Assemble the original singleton by its independently typed fields. -/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k] (U : DiagonalDGA.Algebra.{u,max u v} k)
local notation "B" => (Table.single U)
variable (P : ActualWalkBracket31 B)
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 145000

def actualSingletonGraded31 :
    Graded.{u,v,s} (k:=k) (U:=U) (actualWalkModel31.{u,v,0,s} (L:=B) P) where
  classOf := actualSingletonClassRep31.{u,v,s} U
  zero := actualSingletonClassRepZero31.{u,v,s} U
  unit := actualSingletonClassRepUnit31.{u,v,s} U P
  onto := actualSingletonClassRepOnto31.{u,v,s} U
  exactness := actualSingletonClassRepExact31.{u,v,s} U
  add := actualSingletonClassRepAdd31.{u,v,s} U
  smul := actualSingletonClassRepSmul31.{u,v,s} U

theorem actualSingletonGerstenhaber31 :
    Graded.Gerstenhaber.{u,v,s} (k:=k) (U:=U)
      (P:=actualWalkModel31.{u,v,0,s} (L:=B) P) (actualSingletonGraded31.{u,v,s} U P) := by
  intro p q c d e h
  exact congrArg (fun x : H (actualWalkHochschild31 B) (p+q+1) => ULift.up.{s} x)
    (P.class_of c d e h)

#print axioms actualSingletonGraded31
#print axioms actualSingletonGerstenhaber31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
