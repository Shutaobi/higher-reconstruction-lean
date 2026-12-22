import HigherReconstruction.DiagonalWalkActualSingletonGradedFields31

/-! Constructor of the ordinary graded singleton, with typed checks
for every literal proof field after reducing the same fixed model. -/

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
    Graded.{u,v,s} (k:=k) (U:=U) (actualWalkModel31.{u,v,0,s} (L:=B) P) := by
  refine Graded.mk (k:=k) (U:=U) (P:=actualWalkModel31.{u,v,0,s} (L:=B) P)
    (actualSingletonClassRep31.{u,v,s} U) ?_ ?_ ?_ ?_ ?_ ?_
  · intro c
    exact actualSingletonClassRepZero31.{u,v,s} U c
  · exact actualSingletonClassRepUnit31.{u,v,s} U P
  · intro p x
    exact actualSingletonClassRepOnto31.{u,v,s} U p x
  · intro p c d
    exact actualSingletonClassRepExact31.{u,v,s} U p c d
  · intro p c d e h
    exact actualSingletonClassRepAdd31.{u,v,s} U p c d e
      (fun {_ _ _} w h' => h w h')
  · intro p a c d h
    exact actualSingletonClassRepSmul31.{u,v,s} U p a c d
      (fun {_ _ _} w h' => h w h')

#print axioms actualSingletonGraded31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
