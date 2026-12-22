import HigherReconstruction.DiagonalWalkActualSingletonClassAtModel31

/-! Actual class and old Model.cls, with each projection reduced separately. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

theorem actualSingletonClassAtFixedModel_read31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ) (c : Cycle (Table.single A) (p+1)) :
    actualSingletonClassAtFixedModel31.{u,v,s} A law p c =
      (show (actualSingletonFixedModel31.{u,v,s} A law).groups.X p from
        actualSingletonClassRep31.{u,v,s} A p c) := rfl

theorem actualSingletonFixedModelCls_read31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (c : Cycle (Table.single A) 0) :
    (actualSingletonFixedModel31.{u,v,s} A law).cls c =
      (show (actualSingletonFixedModel31.{u,v,s} A law).groups.X (-1) from
        (ULift.up.{s} (actualWalkClass31 c) :
          ULift.{s} (H (actualWalkHochschild31 (Table.single A)) 0))) := rfl

#print axioms actualSingletonClassAtFixedModel_read31
#print axioms actualSingletonFixedModelCls_read31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
