import HigherReconstruction.DiagonalWalkActualSingletonGradedFields31

/-! A tiny independent readback of the class in the fixed native model.
A and the law are declaration parameters, never section hypotheses. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000

abbrev actualSingletonFixedModel31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) :
    Model.{u,max u v,0,s} (Table.single A) :=
  @PointRecovery.Morita.Hoch.actualWalkModel31.{u,v,0,s}
    k ‹Field k› Unit (Table.single A) law

def actualSingletonClassAtFixedModel31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) (p : ℤ)
    (c : Cycle (Table.single A) (p+1)) : (actualSingletonFixedModel31.{u,v,s} A law).groups.X p :=
  show ULift.{s} (H (actualWalkHochschild31 (Table.single A)) (p+1)) from
    @actualSingletonClassRep31.{u,v,s} k ‹Field k› A p c

#print axioms actualSingletonFixedModel31
#print axioms actualSingletonClassAtFixedModel31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
