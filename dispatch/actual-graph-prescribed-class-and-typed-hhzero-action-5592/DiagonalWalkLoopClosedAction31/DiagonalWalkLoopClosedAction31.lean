import HigherReconstruction.DiagonalGraphLoops

/-! At the same label, the literal nullary read of a closed
representative computes its center action after restricting. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch.Reading.Loops
open DiagonalClasses
universe u v w s a b
variable {k : Type u} [Field k] {U : Type w} {V : Type s}
variable {L : Table.{u,v,w} k U} {M : Table.{u,v,s} k V}
variable {A : Reading.{u,v,w,a} L} {B : Reading.{u,v,s,b} M}

theorem action_of_literal_read31
    (U₀ : A.Loops) (V₀ : B.Loops) (F : L.Embedding M)
    {x : A.Rep} {y : B.Rep} (h : U₀.Pull V₀ F x y) (i : U) :
    F.mapH i i ((A.act (A.classOf x)).val i) =
      (B.act (B.classOf y)).val (F.obj i) := by
  have hz : onCycles (F.arrow.f i i) 0 ((A.jet x).z i) =
      (B.jet y).z (F.obj i) :=
    Subtype.ext (U₀.head V₀ F h i)
  calc
    _ = F.mapH i i (Table.degreeZero ((A.jet x).z i)) :=
      congrArg (F.mapH i i) (A.value x i)
    _ = Table.degreeZero (onCycles (F.arrow.f i i) 0 ((A.jet x).z i)) := by
      unfold Table.degreeZero
      change onH (F.arrow.f i i) 0 (cls (L.hom i i) 0 ((A.jet x).z i)) = _
      rw [onH_cls]
    _ = Table.degreeZero ((B.jet y).z (F.obj i)) :=
      congrArg Table.degreeZero hz
    _ = _ := (B.value y (F.obj i)).symm

#print axioms action_of_literal_read31
end HigherReconstruction.PointRecovery.Morita.Hoch.Reading.Loops
end
