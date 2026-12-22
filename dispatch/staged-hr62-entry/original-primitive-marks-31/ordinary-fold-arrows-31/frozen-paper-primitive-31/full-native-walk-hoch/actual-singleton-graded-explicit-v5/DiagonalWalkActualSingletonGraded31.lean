import HigherReconstruction.DiagonalWalkActualSingletonGradedCore31

/-! Read the original representative bracket from the structure's
actual rep, without field notation for an auxiliary theorem. -/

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

theorem actualSingletonGerstenhaber31 :
    Graded.Gerstenhaber.{u,v,s} (k:=k) (U:=U)
      (P:=actualWalkModel31.{u,v,0,s} (L:=B) P) (actualSingletonGraded31.{u,v,s} U P) := by
  intro p q c d e h
  obtain ⟨a, ha, hk⟩ := ActualWalkBracket31.rep (L:=B) P p q c d
  have ht : @e.terms = @a.terms := by
    funext x y n w h'
    exact (h w h').trans (ha w h').symm
  have same {e a : Cycle B (p+q+1)} (h' : @e.terms = @a.terms) : e=a := by
    cases e
    cases a
    congr
  change ULift.up.{s} (actualWalkClass31 e) =
    ULift.up.{s} (ActualWalkBracket31.run (L:=B) P p q (actualWalkClass31 c) (actualWalkClass31 d))
  exact congrArg (fun x : H (actualWalkHochschild31 B) (p+q+1) => ULift.up.{s} x)
    ((congrArg actualWalkClass31 (same ht)).trans hk)

#print axioms actualSingletonGraded31
#print axioms actualSingletonGerstenhaber31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
