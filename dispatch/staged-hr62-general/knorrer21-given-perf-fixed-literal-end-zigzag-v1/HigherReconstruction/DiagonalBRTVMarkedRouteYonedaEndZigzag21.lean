import HigherReconstruction.DiagonalEnhancementRestrict
import HigherReconstruction.DiagonalMoritaTransport
import HigherReconstruction.DiagonalBRTVPerfModel

/-! Restrict an actual given marked dg Route to one label. For a given
enhanced Perf comparison, keep its two actual dg Yoneda maps. No
essential surjectivity of Yoneda or H⁰-only lifting is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open DiagonalDGA
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}

theorem Route.givenCarries_endZigzag21 (r : Route C D) {X : C.Obj} {Y : D.Obj}
    (h : r.carries X Y) : Zigzag (C.dg.atLabel X) (D.dg.atLabel Y) :=
  (r.restrict (fun _ : Unit => X) (fun _ : Unit => Y) (fun _ => h)).ends ()

theorem OnPerfect.givenYonedaCarries_endZigzag21 (p : OnPerfect C D)
    {X : C.Obj} {Y : D.Obj} (h : p.equiv.carries (p.left.yoneda.obj X) (p.right.yoneda.obj Y)) :
    Zigzag (C.dg.atLabel X) (D.dg.atLabel Y) := by
  have left : Zigzag (C.dg.atLabel X) (p.left.model.dg.atLabel (p.left.yoneda.obj X)) :=
    .right (p.left.yoneda.arrow.algebra X) (p.left.yoneda.arrow.checked X)
  have right : Zigzag (D.dg.atLabel Y) (p.right.model.dg.atLabel (p.right.yoneda.obj Y)) :=
    .right (p.right.yoneda.arrow.algebra Y) (p.right.yoneda.arrow.checked Y)
  exact left.trans ((p.equiv.givenCarries_endZigzag21 h).trans right.symm)

#print axioms Route.givenCarries_endZigzag21
#print axioms OnPerfect.givenYonedaCarries_endZigzag21
end HigherReconstruction.PointRecovery.Morita
end
