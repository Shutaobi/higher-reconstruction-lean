import HigherReconstruction.DiagonalEnhancementRoute

/-! A four-edge dg zigzag with two compared points in the genuine
common target. Retain the actual Match on the marked objects. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Route
universe u v w
variable {k : Type u} [Field k]
variable {A B C D E : PointRecovery.Morita.Category.{u,v,w} k}

def viaCommonQuartet31 (l : QuasiEquivalence B A) (p : QuasiEquivalence B C)
    (q : QuasiEquivalence D C) (r : QuasiEquivalence D E) : Route A E :=
  .trans (.symm (.forward l)) (.trans (.forward p)
    (.trans (.symm (.forward q)) (.forward r)))

theorem viaCommonQuartet_carries31
    (l : QuasiEquivalence B A) (p : QuasiEquivalence B C)
    (q : QuasiEquivalence D C) (r : QuasiEquivalence D E)
    (x : B.Obj) (y : D.Obj) {a : A.Obj} {e : E.Obj}
    (ha : Nonempty (A.dg.Match (l.obj x) a))
    (hc : Nonempty (C.dg.Match (p.obj x) (q.obj y)))
    (he : Nonempty (E.dg.Match (r.obj y) e)) :
    (viaCommonQuartet31 l p q r).carries a e :=
  ⟨x,ha,q.obj y,hc,y,⟨Table.Match.refl _ _⟩,he⟩

#print axioms viaCommonQuartet31
#print axioms viaCommonQuartet_carries31
end HigherReconstruction.PointRecovery.Morita.Route
end
