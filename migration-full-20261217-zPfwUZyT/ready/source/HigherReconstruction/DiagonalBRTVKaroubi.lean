import HigherReconstruction.DiagonalBRTVSummand
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


namespace Karoubi
variable {T : Type w} {M : Table.{u,v,w} k T}

theorem split_lift (F : L.Embedding M) (h : closed L)
    (x : S) (e : M.Hom (F.obj x) (F.obj x) 0)
    (he : M.comp (zero_add 0) e e = e) :
    ∃ (y : S) (i : M.Hom (F.obj y) (F.obj x) 0) (p : M.Hom (F.obj x) (F.obj y) 0),
      M.comp (zero_add 0) p i = M.ident (F.obj y) ∧ M.comp (zero_add 0) i p = e := by
  obtain ⟨d,hd⟩ := (onH_bij _ (F.arrow.quasi x x) 0).surjective e
  have e' : L.comp (zero_add 0) d d = d := by
    apply (onH_bij _ (F.arrow.quasi x x) 0).injective
    rw [F.arrow.composition,hd]
    exact he
  obtain ⟨y,i,p,a,b⟩ := h x d e'
  refine ⟨y,onH (F.arrow.f y x) 0 i,onH (F.arrow.f x y) 0 p,?_,?_⟩
  · exact (F.arrow.composition (zero_add 0) p i).symm.trans
      ((congrArg _ a).trans (F.arrow.identity y))
  · exact (F.arrow.composition (zero_add 0) i p).symm.trans ((congrArg _ b).trans hd)

/-- A quasi-fully faithful functor exhibiting the target as the
summand-closure of a category already complete in degree zero is a
quasi-equivalence. There is no need to upgrade the retracts to strict
chain-level identities. -/
def equivalence (F : L.Embedding M) (h : closed L)
    (dense : ∀ y, ∃ x, M.Split y (F.obj x)) :
    QuasiEquivalence (Category.mk S L) (Category.mk T M) where
  toEmbedding := F
  dense y := by
    obtain ⟨x,i,p,hi⟩ := dense y
    obtain ⟨z,j,q,hj,e⟩ := split_lift F h x _ (idem i p hi)
    exact ⟨z,unique j q i p hj hi e⟩

#print axioms split_lift
#print axioms equivalence
end Karoubi
end Table
end HigherReconstruction.PointRecovery.Morita
end
