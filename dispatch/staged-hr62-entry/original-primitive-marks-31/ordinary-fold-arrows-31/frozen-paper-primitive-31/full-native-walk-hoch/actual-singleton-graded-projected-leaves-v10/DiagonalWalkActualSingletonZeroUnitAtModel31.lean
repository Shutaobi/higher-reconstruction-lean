import HigherReconstruction.DiagonalWalkActualSingletonFixedProjections31

/-! Zero and the literal marked unit, reducing only their exact projections. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

theorem actualSingletonFixedZero31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (c : Cycle (Table.single A) 0) :
    actualSingletonClassAtFixedModel31.{u,v,s} A law (-1) (zeroUp c) =
      (actualSingletonFixedModel31.{u,v,s} A law).cls c := by
  rw [actualSingletonClassAtFixedModel_read31, actualSingletonFixedModelCls_read31]
  exact actualSingletonClassRepZero31.{u,v,s} A c

theorem actualSingletonFixedUnit31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) :
    (actualSingletonFixedModel31.{u,v,s} A law).groups.one =
        (actualSingletonFixedModel31.{u,v,s} A law).cls (Cycle.fromCenter (MonoObject.strictUnit A)) := by
  change (actualWalkModel31.{u,v,0,s} (L:=Table.single A) law).groups.one =
    (actualWalkModel31.{u,v,0,s} (L:=Table.single A) law).cls (Cycle.fromCenter (MonoObject.strictUnit A))
  exact actualSingletonClassRepUnit31.{u,v,s} A law

#print axioms actualSingletonFixedZero31
#print axioms actualSingletonFixedUnit31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
