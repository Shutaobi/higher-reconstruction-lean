import HigherReconstruction.DiagonalWalkActualBracketRestriction31

/-! Change only the unused lower universe index of the fixed actual
bracket: its operation and its formula on cycles are read literally. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk DiagonalClasses DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,max u v,w} k S}
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 145000

def actualWalkBracketAtMax31 (B : ActualWalkBracket31.{u,v,w} L) :
    ActualWalkBracket31.{u,max u v,w} L where
  run p q x y := B.run p q x y
  rep p q c d := B.rep p q c d

theorem actualWalkBracketAtMax31_run31 (B : ActualWalkBracket31.{u,v,w} L) (p q : ℤ)
    (x : H (actualWalkHochschild31 L) (p+1)) (y : H (actualWalkHochschild31 L) (q+1)) :
    (actualWalkBracketAtMax31.{u,v,w} B).run p q x y = B.run p q x y := rfl

theorem actualWalkBracketAtMax31_rep31 (B : ActualWalkBracket31.{u,v,w} L) (p q : ℤ)
    (c : Cycle L (p+1)) (d : Cycle L (q+1)) :
    (actualWalkBracketAtMax31.{u,v,w} B).rep p q c d = B.rep p q c d := rfl

#print axioms actualWalkBracketAtMax31
#print axioms actualWalkBracketAtMax31_run31
#print axioms actualWalkBracketAtMax31_rep31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
