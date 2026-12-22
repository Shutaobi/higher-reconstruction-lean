import HigherReconstruction.DiagonalWalkActualBracketAtMax31
import HigherReconstruction.DiagonalWalkActualModel31

/-! Same native Walk complex, marked unit, and cycle readback at the
normalized universe used by the original Standard. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalClasses DiagonalTower
universe u v w s
variable {k : Type u} [Field k] {X : Type w} {L : Table.{u,max u v,w} k X}
set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 142000

theorem actualWalkValuesAtMax_read31 (P : ActualWalkBracket31.{u,v,w} L) :
    actualWalkValues31.{u,max u v,w,s} (L:=L) (actualWalkBracketAtMax31.{u,v,w} P) =
      actualWalkValues31.{u,v,w,s} (L:=L) P := rfl

theorem actualWalkModelAtMax_read31 (P : ActualWalkBracket31.{u,v,w} L) :
    actualWalkModel31.{u,max u v,w,s} (L:=L) (actualWalkBracketAtMax31.{u,v,w} P) =
      actualWalkModel31.{u,v,w,s} (L:=L) P := rfl

theorem actualWalkModelAtMax_unit31 (P : ActualWalkBracket31.{u,v,w} L) :
    (actualWalkModel31.{u,max u v,w,s} (L:=L) (actualWalkBracketAtMax31.{u,v,w} P)).groups.one =
      (actualWalkModel31.{u,v,w,s} (L:=L) P).groups.one := rfl

theorem actualWalkModelAtMax_cls31 (P : ActualWalkBracket31.{u,v,w} L) (c : Cycle L 0) :
    (actualWalkModel31.{u,max u v,w,s} (L:=L) (actualWalkBracketAtMax31.{u,v,w} P)).cls c =
      (actualWalkModel31.{u,v,w,s} (L:=L) P).cls c := rfl

#print axioms actualWalkValuesAtMax_read31
#print axioms actualWalkModelAtMax_read31
#print axioms actualWalkModelAtMax_unit31
#print axioms actualWalkModelAtMax_cls31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
