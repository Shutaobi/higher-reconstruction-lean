import HigherReconstruction.DiagonalWalkActualSingletonGradedFields31

/-! Use the exact constructor telescope observed on the PC and name
the seven terms separately, without record elaboration. -/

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

private abbrev singletonFixedModel31 (theBracket : ActualWalkBracket31 (Table.single U)) :
    Model.{u,max u v,0,s} (Table.single U) :=
  @PointRecovery.Morita.Hoch.actualWalkModel31.{u,v,0,s}
    k ‹Field k› Unit (Table.single U) theBracket

private def singletonFixedClass31 (p : ℤ) (c : Cycle B (p+1)) :
    (singletonFixedModel31.{u,v,s} U P).groups.X p :=
  actualSingletonClassRep31.{u,v,s} U p c

private theorem singletonFixedZero31 (c : Cycle B 0) :
    singletonFixedClass31.{u,v,s} U P (-1) (zeroUp c) =
      (singletonFixedModel31.{u,v,s} U P).cls c :=
  actualSingletonClassRepZero31.{u,v,s} U c

private theorem singletonFixedUnit31 :
    (singletonFixedModel31.{u,v,s} U P).groups.one =
      (singletonFixedModel31.{u,v,s} U P).cls (Cycle.fromCenter (MonoObject.strictUnit U)) :=
  actualSingletonClassRepUnit31.{u,v,s} U P

private theorem singletonFixedOnto31 (p : ℤ) :
    Function.Surjective (singletonFixedClass31.{u,v,s} U P p) :=
  actualSingletonClassRepOnto31.{u,v,s} U p

private theorem singletonFixedExact31 (p : ℤ) (c d : Cycle B (p+1)) :
    singletonFixedClass31.{u,v,s} U P p c = singletonFixedClass31.{u,v,s} U P p d ↔
      Rel (p:=p) c d :=
  actualSingletonClassRepExact31.{u,v,s} U p c d

private theorem singletonFixedAdd31 (p : ℤ) (c d e : Cycle B (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (hw : w.deg+(p+1)=n),
      e.terms w hw = c.terms w hw + d.terms w hw) :
    singletonFixedClass31.{u,v,s} U P p e =
      singletonFixedClass31.{u,v,s} U P p c + singletonFixedClass31.{u,v,s} U P p d :=
  @actualSingletonClassRepAdd31.{u,v,s} k ‹Field k› U p c d e (@h)

private theorem singletonFixedSmul31 (p : ℤ) (a : k) (c d : Cycle B (p+1))
    (h : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (hw : w.deg+(p+1)=n),
      d.terms w hw = a • c.terms w hw) :
    singletonFixedClass31.{u,v,s} U P p d = a • singletonFixedClass31.{u,v,s} U P p c :=
  @actualSingletonClassRepSmul31.{u,v,s} k ‹Field k› U p a c d (@h)

def actualSingletonGraded31 :
    Graded.{u,v,s} (k:=k) (U:=U) (actualWalkModel31.{u,v,0,s} (L:=B) P) :=
  @Graded.mk.{u,v,s} k ‹Field k› U (singletonFixedModel31.{u,v,s} U P)
    (singletonFixedClass31.{u,v,s} U P)
    (singletonFixedZero31.{u,v,s} U P)
    (singletonFixedUnit31.{u,v,s} U P)
    (singletonFixedOnto31.{u,v,s} U P)
    (singletonFixedExact31.{u,v,s} U P)
    (singletonFixedAdd31.{u,v,s} U P)
    (singletonFixedSmul31.{u,v,s} U P)

#print axioms singletonFixedModel31
#print axioms singletonFixedClass31
#print axioms singletonFixedZero31
#print axioms singletonFixedUnit31
#print axioms singletonFixedOnto31
#print axioms singletonFixedExact31
#print axioms singletonFixedAdd31
#print axioms singletonFixedSmul31
#print axioms actualSingletonGraded31
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
end
