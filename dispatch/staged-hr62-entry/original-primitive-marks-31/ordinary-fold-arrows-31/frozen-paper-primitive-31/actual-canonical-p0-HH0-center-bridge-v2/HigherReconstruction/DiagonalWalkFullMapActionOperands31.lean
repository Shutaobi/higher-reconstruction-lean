import HigherReconstruction.DiagonalWalkTransfer

/-! Type the two evaluations separately in the target cohomology
group. These are exactly the same model's act and literal transfer. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.FullMap
open Table.Walk DiagonalClasses
universe u v w s a b
variable {k : Type u} [Field k] {U : Type w} {V : Type s}
variable {L : Table.{u,v,w} k U} {M : Table.{u,v,s} k V}
variable {F : L.Embedding M} {q : Total F}
variable {P : Model.{u,v,w,a} L} {Q : Model.{u,v,s,b} M}
variable (E : FullMap F q P Q)

def actionPullValue31 (x : Q.groups.X (-1)) (i : U) : M.Hom (F.obj i) (F.obj i) 0 :=
  let a : L.Hom i i 0 := (P.reading.act (E.run.run (-1) x)).val i
  onH (F.arrow.f i i) 0 a

def actionTargetValue31 (x : Q.groups.X (-1)) (i : U) : M.Hom (F.obj i) (F.obj i) 0 :=
  (Q.reading.act x).val (F.obj i)

#print axioms actionPullValue31
#print axioms actionTargetValue31
end HigherReconstruction.PointRecovery.Morita.Hoch.FullMap
end
