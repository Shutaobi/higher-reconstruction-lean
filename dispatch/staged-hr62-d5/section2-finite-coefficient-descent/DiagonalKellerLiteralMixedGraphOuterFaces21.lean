import HigherReconstruction.DiagonalWalkFaces
import HigherReconstruction.DiagonalGraphTable

/-! The two boundary cases in which the actual mixed graph letter is
itself an outer face. Both keep the original Walk evaluation and read
the result in the original B-Hom, with the signs of front/finalFace. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalMixedGraph_frontMixed21 {a : S} {b₀ b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : p-1+(u.map (right F)).deg+r+1=n) :
    front (n:=n) f
      (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a) (p:=p) z
        (u.map (right F))) h =
      twist (r*(p-1))
        (M.m (a:=b₀) (b:=b) (c:=F.obj a)
          (show p+((u.map (right F)).deg+r)=n by omega)
          z (f (u.map (right F)) rfl)) := rfl

theorem literalMixedGraph_finalMixed21 {a a₁ : S} {b : T} {p r n : ℤ}
    (f : TermsAt (glue F) r) (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p)
    (h : (v.map (left F)).deg+(p-1+0)+r+1=n) :
    following (n:=n) f (v.map (left F)) z (.nil (Sum.inr b)) h =
      -twist ((v.map (left F)).deg+r)
        (M.m (a:=b) (b:=F.obj a) (c:=F.obj a₁)
          (show ((v.map (left F)).deg+r)+p=n by omega)
          (F.push a a₁ ((v.map (left F)).deg+r) (f (v.map (left F)) rfl)) z) := rfl

#print axioms literalMixedGraph_frontMixed21
#print axioms literalMixedGraph_finalMixed21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
