import HigherReconstruction.DiagonalWalkActualPanels31
import HigherReconstruction.DiagonalWalkActualBracketAtMax31

/-! Read the exact old Panels with its model's middle universe normalized
before any Standard record is built. The graph laws are only retyped;
they refer to the same literal maps. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk
universe u v w
variable {k : Type u} [Field k]
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

def actualKellerSameSizeAtMax31 (K : LiteralKellerSameSize31.{u,v,w} k) :
    LiteralKellerSameSize31.{u,max u v,w} k where
  right F r := K.right F r
  left F r := K.left F r

theorem actualKellerAcrossAtMax31 (K : LiteralKellerAcrossRight31.{u,v,w} k) :
    LiteralKellerAcrossRight31.{u,max u v,w} k := by
  intro C D F r
  exact K F r

variable (Bs : ∀ C : Category.{u,max u v,0} k, ActualWalkBracket31 C.dg)
  (Bl : ∀ C : Category.{u,max u v,w} k, ActualWalkBracket31 C.dg)
  (Ks : LiteralKellerSameSize31.{u,v,0} k) (Kl : LiteralKellerSameSize31.{u,v,w} k)
  (Ka : LiteralKellerAcrossRight31.{u,v,w} k)

def actualWalkPanelsAtMax31 : Panels.{u,max u v,w} k :=
  actualWalkPanels31.{u,max u v,w}
    (fun C => actualWalkBracketAtMax31.{u,v,0} (Bs C))
    (fun C => actualWalkBracketAtMax31.{u,v,w} (Bl C))
    (actualKellerSameSizeAtMax31.{u,v,0} Ks) (actualKellerSameSizeAtMax31.{u,v,w} Kl)
    (actualKellerAcrossAtMax31.{u,v,w} Ka)

theorem actualWalkPanelsAtMax31_smallModel31 (C : Category.{u,max u v,0} k) :
    (actualWalkPanelsAtMax31.{u,v,w} Bs Bl Ks Kl Ka).small.atCat C =
      actualWalkModel31.{u,max u v,0,w} (L:=C.dg) (actualWalkBracketAtMax31.{u,v,0} (Bs C)) := rfl

theorem actualWalkPanelsAtMax31_across31 {C : Category.{u,max u v,0} k}
    {D : Category.{u,max u v,w} k} (F : C.dg.Embedding D.dg) (q : Total F) :
    (actualWalkPanelsAtMax31.{u,v,w} Bs Bl Ks Kl Ka).across F q =
      actualWalkFullMap31.{u,max u v,0,w,w,0} 
        (actualWalkBracketAtMax31.{u,v,0} (Bs C)) (actualWalkBracketAtMax31.{u,v,w} (Bl D)) q := rfl

#print axioms actualKellerSameSizeAtMax31
#print axioms actualKellerAcrossAtMax31
#print axioms actualWalkPanelsAtMax31
#print axioms actualWalkPanelsAtMax31_smallModel31
#print axioms actualWalkPanelsAtMax31_across31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
