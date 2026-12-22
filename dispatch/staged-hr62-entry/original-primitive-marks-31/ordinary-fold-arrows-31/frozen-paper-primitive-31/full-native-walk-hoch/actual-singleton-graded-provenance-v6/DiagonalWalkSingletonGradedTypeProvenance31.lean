import HigherReconstruction.DiagonalWalkActualSingletonGradedFields31

/-! The bare type; no constructor tactic can hide an elaboration error. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
universe u v s
variable {k : Type u} [Field k] (U : DiagonalDGA.Algebra.{u,max u v} k)
variable (P : ActualWalkBracket31 (Table.single U))
set_option autoImplicit false
def diagnosticActualSingletonGradedType31 : Type _ :=
  Graded.{u,v,s} (k:=k) (U:=U)
    (actualWalkModel31.{u,v,0,s} (L:=Table.single U) P)
#print axioms diagnosticActualSingletonGradedType31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
