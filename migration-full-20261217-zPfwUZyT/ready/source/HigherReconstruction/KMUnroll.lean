import HigherReconstruction.KMRoute
import HigherReconstruction.KLSource
import HigherReconstruction.KLSink

/-! Apply pointed degree-zero naturality only on the family of actual probe endomorphisms. -/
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
open Assemble HigherReconstruction.Periodic
variable {C D : Category.{u,u,u+1} k} (Y : Cat.World.{u,u+1} k)
  (F : MF S f m n) (y : Y.O)

theorem routed (a : (world k f).dg.Embedding C.dg)
    (b : Y.enhancement.dg.Embedding D.dg)
    (r : Route D C) (l : F.ZE k → Y.enhancement.dg.Hom y y 0)
    (nat : OnArrows r (b.obj y) (a.obj (X F))
      (push b y l) (push a (X F) mLabel)) :
    ∃ z : COS.Zigzag (Roll.L k F) (Y.B.endDG y), ∀ j : F.ZE k,
      Y.B.cohom y y 0 (z.equiv 0 ((Roll.classesE k F (i:=0) rfl).q j)) =
        Y.B.zeroClass y y (l j) := by
  obtain ⟨p,hp⟩ := (tracks_push a (X F) mLabel).trans
    (nat.tracks.symm.trans (tracks_push b y l).symm)
  let g := (evaluated Y y).edge (evaluated_test Y y)
  refine ⟨(((COS.Zigzag.nil _).bwd (dgEdge k F)).concat p).fwd g,fun j => ?_⟩
  rw [COS.Zigzag.equiv_fwd,COS.Zigzag.concat_equiv,COS.Zigzag.equiv_bwd,
    COS.Zigzag.equiv_nil,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,LinearEquiv.refl_apply,←mLabel_read,
    LinearEquiv.symm_apply_apply,hp]
  exact evaluated_read Y y (l j)

#print axioms routed

end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.MF.ProbeModel
