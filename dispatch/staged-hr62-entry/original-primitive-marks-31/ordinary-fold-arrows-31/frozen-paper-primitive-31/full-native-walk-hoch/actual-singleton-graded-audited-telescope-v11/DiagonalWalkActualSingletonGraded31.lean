import HigherReconstruction.DiagonalWalkActualSingletonGradedCore31

/-! Gerstenhaber is the actual bracket on the original singleton, with
its same representative coefficients and no additional comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

theorem actualSingletonGerstenhaber31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) :
    Graded.Gerstenhaber.{u,v,s} (k:=k) (U:=A)
      (P:=actualWalkModel31.{u,v,0,s} (L:=Table.single A) law) (actualSingletonGraded31.{u,v,s} A law) := by
  intro p q c d e h
  have hc := ActualWalkBracket31.class_of (L:=Table.single A) law c d e (@h)
  change ULift.up.{s} (actualWalkClass31 e) =
    ULift.up.{s} (ActualWalkBracket31.run (L:=Table.single A) law p q (actualWalkClass31 c) (actualWalkClass31 d))
  exact congrArg (fun x : H (actualWalkHochschild31 (Table.single A)) (p+q+1) => ULift.up.{s} x) hc

#print axioms actualSingletonGraded31
#print axioms actualSingletonGerstenhaber31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
