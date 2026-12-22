import HigherReconstruction.DiagonalWalkActualTheory31
import HigherReconstruction.DiagonalWalkPanels

/-! The literal left/right and across restrictions in the same
multisorted signed cochain model at the two original object universes. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Hoch
open Table.Walk Table.Graph
universe u v w
variable {k : Type u} [Field k]
set_option maxHeartbeats 1330000
set_option synthInstance.maxHeartbeats 145000

/-- The same target-side Keller restriction when only the source
object universe is small. The functor need not be an equivalence. -/
def LiteralKellerAcrossRight31 (k : Type u) [Field k] : Prop :=
  ∀ {C : Category.{u,max u v,0} k} {D : Category.{u,max u v,w} k}
    (F : C.dg.Embedding D.dg) (r : ℤ),
    Function.Bijective (actualWalkPullH31 (A:=Table.Graph.right F) (right_total F) r)

def actualWalkPanels31 (Bs : ∀ C : Category.{u,max u v,0} k, ActualWalkBracket31 C.dg)
    (Bl : ∀ C : Category.{u,max u v,w} k, ActualWalkBracket31 C.dg)
    (Ks : LiteralKellerSameSize31.{u,v,0} k) (Kl : LiteralKellerSameSize31.{u,v,w} k)
    (Ka : LiteralKellerAcrossRight31.{u,v,w} k) : Panels.{u,max u v,w} k where
  large := actualWalkTheory31.{u,v,w,0} Bl Kl
  small := actualWalkTheory31.{u,v,0,w} Bs Ks
  across {C D} _F q := actualWalkFullMap31.{u,v,0,w,w,0} (Bs C) (Bl D) q
  quasi {_C D} F := actualWalkFullMap31_bij.{u,v,w,w,0,0}
    (Bl D) (Bl (attach F)) (right_total F) (Ka F)

#print axioms actualWalkPanels31
end HigherReconstruction.PointRecovery.Morita.Hoch
end
