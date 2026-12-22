import HigherReconstruction.DiagonalWalkActualSingletonZeroUnitAtModel31
import HigherReconstruction.DiagonalWalkActualSingletonRemainingLawsAtModel31

/-! Exactly the original Graded constructor with all independently
checked projections now in the same telescope. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open PointRecovery.Morita PointRecovery.Morita.Table PointRecovery.Morita.Table.Walk
open PointRecovery.Morita.Hoch DiagonalClasses DiagonalTower
universe u v s
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

def actualSingletonGraded31 (A : DiagonalDGA.Algebra.{u,max u v} k)
    (law : ActualWalkBracket31 (Table.single A)) :
    Graded.{u,v,s} (k:=k) (U:=A) (actualWalkModel31.{u,v,0,s} (L:=Table.single A) law) :=
  @Graded.mk.{u,v,s} k ‹Field k› A (actualSingletonFixedModel31.{u,v,s} A law)
    (actualSingletonClassAtFixedModel31.{u,v,s} A law)
    (actualSingletonFixedZero31.{u,v,s} A law)
    (actualSingletonFixedUnit31.{u,v,s} A law)
    (actualSingletonFixedOnto31.{u,v,s} A law)
    (actualSingletonFixedExact31.{u,v,s} A law)
    (actualSingletonFixedAdd31.{u,v,s} A law)
    (actualSingletonFixedSmul31.{u,v,s} A law)

#print axioms actualSingletonGraded31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
