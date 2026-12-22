import HigherReconstruction.KHSheet

/-! Restriction of a completed comparison through the two actual full embeddings. No essential-surjectivity assumption on either raw embedding. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
open PointRecovery.Morita PointRecovery.Morita.Z2 DiagonalRight DiagonalRect
open HHPrimitive Roll Unroll
universe u v
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000
set_option synthInstance.maxHeartbeats 170000
variable {k S : Type u} [Field k] [CommRing S] [Algebra k S] {m n : ℕ} {f : S}
  {i j l : ℤ}
namespace Carries
open Assemble PointRecovery
variable {A B C D : Category.{u,u,u+1} k}

theorem corner (x : A.Obj) (a : A.dg.Embedding C.dg) :
    Morita.Zigzag (A.dg.atLabel x) (C.dg.atLabel (a.obj x)) :=
  .right (a.arrow.algebra x) (a.arrow.checked x)

theorem across {x : A.Obj} {y : B.Obj}
    (a : A.dg.Embedding C.dg) (b : B.dg.Embedding D.dg)
    (r : Route D C) (h : r.carries (b.obj y) (a.obj x)) :
    Morita.Zigzag (A.dg.atLabel x) (B.dg.atLabel y) := by
  have e : Morita.Zigzag (D.dg.atLabel (b.obj y)) (C.dg.atLabel (a.obj x)) :=
    (r.restrict (fun _ : Unit => b.obj y) (fun _ => a.obj x) (fun _ => h)).ends ()
  exact (corner (A:=A) (C:=C) x a).trans (e.symm.trans (corner (A:=B) (C:=D) y b).symm)

end Carries

open HigherReconstruction.Periodic
variable {C D : Category.{u,u,u+1} k} (Y : Cat.World.{u,u+1} k)
  (F : MF S f m n) (y : Y.O)

theorem quotient (a : (world k f).dg.Embedding C.dg)
    (b : Y.enhancement.dg.Embedding D.dg)
    (r : Route D C) (h : r.carries (b.obj y) (a.obj (X F))) :
    Nonempty (COS.Zigzag (Roll.L k F) (Y.B.endDG y)) := by
  have z := Assemble.assembled (Carries.across
    (A:=world k f) (B:=Y.enhancement) (C:=C) (D:=D) (x:=X F) (y:=y) a b r h)
  exact ⟨(((COS.Zigzag.nil _).bwd (dgEdge k F)).concat z.some).fwd
    ((Assemble.evaluated Y y).edge (Assemble.evaluated_test Y y))⟩

#print axioms Carries.across
#print axioms quotient

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
