import HigherReconstruction.DiagonalKellerLiteralGraphLeftLast21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphOuterFaces21

/-! The original A→mixed connecting term on the literal last
mixed edge and its vanishing when the last edge is pure B. The
positive sign retains both minus signs: last outer face and d_out-RHS. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk DiagonalWeights

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M)

theorem literalGraphLeftConnecting_lastMixed21 {a a₁ : S} {b : T} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphStartsRightZero21 F (rawCoeff31 f))
    (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p)
    (h : (v.map (left F)).deg+(p-1+0)+r=n) :
    let W := (v.map (left F)).append (cons (L:=glue F) (x:=Sum.inr b) (y:=Sum.inl a) (p:=p)
      z (.nil (Sum.inr b)))
    rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1)
      (by change ((v.map (left F)).append (cons (L:=glue F) (x:=Sum.inr b)
                    (y:=Sum.inl a) (p:=p) z (.nil (Sum.inr b)))).deg+(r+1)=n+1
          rw [deg_append,deg_cons,deg_nil]; omega) =
      twist ((v.map (left F)).deg+r)
        (M.m (a:=b) (b:=F.obj a) (c:=F.obj a₁)
          (show ((v.map (left F)).deg+r)+p=n+1 by omega)
          (F.push a a₁ ((v.map (left F)).deg+r) (rawCoeff31 f (v.map (left F)) rfl)) z) := by
  intro W
  calc
    _ = -finalFace (rawCoeff31 f) (v.map (left F)) z (congrArg (·+1) h) :=
      literalGraphStartsRightZero_rawDiff_last21 F f hf (v.map (left F)) z h
    _ = _ := by
      have e := literalMixedGraph_finalMixed21 F (rawCoeff31 f) v z (congrArg (·+1) h)
      rw [following_nil] at e
      rw [e,neg_neg]

theorem literalGraphLeftConnecting_lastRight_zero21 {b₀ b : T} {z : S ⊕ T} {p r n : ℤ}
    (f : RawTerms31 (glue F) r) (hf : LiteralGraphStartsRightZero21 F (rawCoeff31 f))
    (v : Walk (glue F) (.inr b) z) (a : (M.hom b₀ b).X p)
    (h : v.deg+(p-1+0)+r=n) :
    let W := v.append (cons (L:=glue F) ((right F).push b₀ b p a) (.nil (Sum.inr b₀)))
    rawCoeff31 (rawDiff31 (glue F) r f) W (n:=n+1)
      (by change (v.append (cons (L:=glue F) ((right F).push b₀ b p a) (.nil (Sum.inr b₀)))).deg+
          (r+1)=n+1
          rw [deg_append,deg_cons,deg_nil]; omega) = 0 := by
  intro W
  apply (literalGraphStartsRightZero_rawDiff_last21 F f hf v ((right F).push b₀ b p a) h).trans
  unfold finalFace
  simp only [hf v rfl,map_zero,LinearMap.zero_apply,twist_zero,neg_zero]

#print axioms literalGraphLeftConnecting_lastMixed21
#print axioms literalGraphLeftConnecting_lastRight_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
