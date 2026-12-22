import HigherReconstruction.KQAssembled

/-! Read composition on the literal assembled end of a chosen object.
The degree-p arrow is on the left of the degree-q arrow, so q is
performed first. This is the same multiplication, not only a unit read. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalDGA DiagonalClasses HHPrimitive
universe u v

attribute [local instance] ring alg

variable {k : Type u} [Field k] {S : Type v} (L : Table.{u,u,v} k S) (x : S)

theorem actualEndGrade_comp_cls21 {p q n : ℤ} (e : p+q=n)
    (a : L.ZMap x x p) (b : L.ZMap x x q) :
    grade (L.atLabel x) n (L.comp e (cls (L.hom x x) p a) (cls (L.hom x x) q b)) =
      Periodic.cls (dg (L.atLabel x)) n
        (Periodic.product (onCycle (L.atLabel x) p a) (onCycle (L.atLabel x) q b) e) := by
  rw [L.comp_cls e a b]
  refine (grade_class (L.atLabel x) n
    (show cycles (L.atLabel x).c n from L.zcomp e a b)).trans ?_
  apply congrArg (Periodic.cls (dg (L.atLabel x)) n)
  apply Subtype.ext
  change put (L.atLabel x) n (L.m e a.val b.val) =
    put (L.atLabel x) p a.val * put (L.atLabel x) q b.val
  exact (put_prod (L.atLabel x) e a.val b.val).symm

#print axioms actualEndGrade_comp_cls21
end HigherReconstruction.PointRecovery.Morita.Assemble
end
