import HigherReconstruction.DiagonalBRTVSlice
import HigherReconstruction.DiagonalEnhancementPull

/-! Read a center through a forward quasi-equivalence into a full
target cut via its unchanged ambient embedding. All Hom arguments
are pinned before any concrete matrix or chart specialization. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.QuasiEquivalence
universe u v w
variable {k : Type u} [Field k] {C D : Category.{u,v,w} k}
variable {P : D.Obj → Prop}

def forgetTargetCut21 (q : QuasiEquivalence C (Slice.cut D P)) : C.dg.Embedding D.dg where
  obj x := (q.obj x).val
  arrow := q.toEmbedding.arrow

theorem fullTargetCut_center21 (q : QuasiEquivalence C (Slice.cut D P))
    (c : (Slice.cut D P).dg.Center) (z : D.dg.Center)
    (h : ∀ Y : Subtype P, c.val Y = z.val Y.val) :
    (Route.forward q).center c = (forgetTargetCut21 q).restrictCenter z := by
  let e := forgetTargetCut21 q
  apply Table.Center.ext
  intro x
  apply (q.toEmbedding.mapH x x).injective
  exact (q.toEmbedding.on_image c x).trans ((h (q.obj x)).trans (e.on_image z x).symm)

#print axioms forgetTargetCut21
#print axioms fullTargetCut_center21
end HigherReconstruction.PointRecovery.Morita.QuasiEquivalence
end
