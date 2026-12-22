import HigherReconstruction.DiagonalKellerLiteralMixedGraphWalkFaces21

/-! The original outer faces when the removed letter is pure and
P_F remains in the word read by the mixed coefficient. A pure A
letter is prepended; a pure B letter is the final letter after the
literal one-P prefix. This is not the first/last P connecting case. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraph_frontPureA21 {a a₁ a₂ : S} {b₀ b : T} {p m r n : ℤ}
    (f : TermsAt (glue F) r) (x : (L.hom a₁ a₂).X p)
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X m) (u : Walk M b₀ b)
    (h : p-1+(literalMixedGraphWalk21 F v z u).deg+r+1=n) :
    front (n:=n) f (literalMixedGraphWalk21 F (Walk.cons x v) z u) h =
      twist (r*(p-1))
        (M.m (a:=b₀) (b:=F.obj a₁) (c:=F.obj a₂)
          (show p+((literalMixedGraphWalk21 F v z u).deg+r)=n by omega)
          (F.push a₁ a₂ p x) (f (literalMixedGraphWalk21 F v z u) rfl)) := rfl

theorem literalMixedGraph_finalPureB21 {a a₁ : S} {b₀ b₁ b : T} {p m r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X m)
    (u : Walk M b₁ b) (y : (M.hom b₀ b₁).X p)
    (h : (literalMixedGraphWalk21 F v z u).deg+(p-1+0)+r+1=n) :
    finalFace (n:=n) f (literalMixedGraphWalk21 F v z u) ((right F).push b₀ b₁ p y) h =
      -twist ((literalMixedGraphWalk21 F v z u).deg+r)
        (M.m (a:=b₀) (b:=b₁) (c:=F.obj a₁)
          (show ((literalMixedGraphWalk21 F v z u).deg+r)+p=n by omega)
          (f (literalMixedGraphWalk21 F v z u) rfl) y) := rfl

#print axioms literalMixedGraph_frontPureA21
#print axioms literalMixedGraph_finalPureB21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
