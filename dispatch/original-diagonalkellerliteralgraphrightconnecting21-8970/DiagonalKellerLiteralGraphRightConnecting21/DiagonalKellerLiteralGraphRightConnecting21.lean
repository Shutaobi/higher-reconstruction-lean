import HigherReconstruction.DiagonalKellerLiteralGraphPureRightScan21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphOuterFaces21
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The original B→mixed connecting term with its native sign. At a
one-P word it is zero unless P is first (the A-prefix is empty).
The remaining formula is the existing P-output/right-B action. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalGraphEndsLeftZero_rawDiff21 {x : S ⊕ T} {a : S} {r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphEndsLeftZero21 F (rawCoeff31 f))
    (w : Walk (glue F) x (.inl a)) (h : w.deg+r=n) :
    rawCoeff31 (rawDiff31 (glue F) r f) w (n:=n+1) (by omega) =
      -front (rawCoeff31 f) w (congrArg (·+1) h) :=
  (rawDiff31_read w h f).trans (by
    rw [hf w h,map_zero,literalGraphEndsLeftZero_rhs21 F (rawCoeff31 f) hf,zero_sub])

theorem literalGraphRightConnecting_firstMixed21 {a : S} {b₀ b : T} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphEndsLeftZero21 F (rawCoeff31 f))
    (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : p-1+(u.map (right F)).deg+r=n) :
    let W := Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a) (p:=p)
      z (u.map (right F))
    rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1)
        (by change (p-1+(u.map (right F)).deg)+(r+1)=n+1; omega) =
      -twist (r*(p-1))
        (M.m (a:=b₀) (b:=b) (c:=F.obj a)
          (show p+((u.map (right F)).deg+r)=n+1 by omega)
          z (rawCoeff31 f (u.map (right F)) rfl)) := by
  intro W
  have hW : W.deg+r=n := h
  exact (literalGraphEndsLeftZero_rawDiff21 F f hf W hW).trans
    (congrArg (fun c : ((glue F).hom (Sum.inr b₀) (Sum.inl a)).X (n+1) => -c)
      (literalMixedGraph_frontMixed21 F (rawCoeff31 f) z u (congrArg (·+1) h)))

theorem literalGraphRightConnecting_firstLeft_zero21 {x : S ⊕ T} {a a' : S} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphEndsLeftZero21 F (rawCoeff31 f))
    (z : (L.hom a a').X p) (u : Walk (glue F) x (.inl a))
    (h : p-1+u.deg+r=n) :
    let W := Walk.cons (L:=glue F) ((left F).push a a' p z) u
    rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1)
      (by change (p-1+u.deg)+(r+1)=n+1; omega) = 0 := by
  intro W
  have hW : W.deg+r=n := h
  apply (literalGraphEndsLeftZero_rawDiff21 F f hf W hW).trans
  dsimp only [W]
  rw [front_cons,hf u rfl,map_zero,twist_zero,neg_zero]

#print axioms literalGraphEndsLeftZero_rawDiff21
#print axioms literalGraphRightConnecting_firstMixed21
#print axioms literalGraphRightConnecting_firstLeft_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
