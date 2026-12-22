import HigherReconstruction.DiagonalKellerLiteralMixedZeroExtensionRaw21
import HigherReconstruction.DiagonalKellerLiteralMixedGraphOuterFaces21

/-! At empty A/B side, the old front/final face would consume P_F.
In the literal mixed zero extension the returned pure coefficient
is zero, so these entries of the old roster contribute nothing.
These are the true boundary conditions for comparing the two lists. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk

universe u v w t h
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

private theorem nativeKellerEmptyExteriorTwistZero21 {V : Type h} [AddCommGroup V] (d : ℤ) :
    twist d (0 : V) = 0 := by
  unfold twist
  split <;> simp

theorem nativeKellerMixedZeroExtension_frontEmptyA21 {a : S} {b₀ b : T} {p r n : ℤ}
    (C : NativeGraphMixedCoeffs21 F r) (z : (M.hom b (F.obj a)).X p) (u : Walk M b₀ b)
    (h : p-1+(u.map (right F)).deg+r+1=n) :
    let R := (nativeGraphEndpointSplit21 F r).symm (0,(0,C))
    let f : TermsAt (glue F) r := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val
    front (n:=n) f (Walk.cons (L:=glue F) (x:=Sum.inr b₀) (y:=Sum.inr b) (z:=Sum.inl a) (p:=p)
      z (u.map (right F))) h = 0 := by
  intro R f
  let E : (M.hom b₀ b).X ((u.map (right F)).deg+r) →ₗ[k] (M.hom b₀ (F.obj a)).X n :=
    M.m (a:=b₀) (b:=b) (c:=F.obj a) (show p+((u.map (right F)).deg+r)=n by omega) z
  have hz : f (u.map (right F)) rfl = 0 := nativeKellerMixedZeroExtension_rightRaw_zero21 F C u rfl
  calc
    _ = twist (r*(p-1)) (E (f (u.map (right F)) rfl)) :=
      literalMixedGraph_frontMixed21 F f z u h
    _ = twist (r*(p-1)) (E 0) := congrArg (fun X => twist (r*(p-1)) (E X)) hz
    _ = _ := by rw [map_zero,nativeKellerEmptyExteriorTwistZero21]

theorem nativeKellerMixedZeroExtension_finalEmptyB21 {a a₁ : S} {b : T} {p r n : ℤ}
    (C : NativeGraphMixedCoeffs21 F r) (v : Walk L a a₁) (z : (M.hom b (F.obj a)).X p)
    (h : (v.map (left F)).deg+(p-1+0)+r+1=n) :
    let R := (nativeGraphEndpointSplit21 F r).symm (0,(0,C))
    let f : TermsAt (glue F) r := rawCoeff31 ((nativeHochActualTensorLinear31 (glue F) r).symm R).val
    following (n:=n) f (v.map (left F)) z (Walk.nil (L:=glue F) (Sum.inr b : S ⊕ T)) h = 0 := by
  intro R f
  let E : (L.hom a a₁).X ((v.map (left F)).deg+r) →ₗ[k] (M.hom b (F.obj a₁)).X n :=
    ((M.m (a:=b) (b:=F.obj a) (c:=F.obj a₁)
      (show ((v.map (left F)).deg+r)+p=n by omega)).flip z).comp
        (F.push a a₁ ((v.map (left F)).deg+r))
  have hz : f (v.map (left F)) rfl = 0 := nativeKellerMixedZeroExtension_leftRaw_zero21 F C v rfl
  calc
    _ = -twist ((v.map (left F)).deg+r) (E (f (v.map (left F)) rfl)) :=
      literalMixedGraph_finalMixed21 F f v z h
    _ = -twist ((v.map (left F)).deg+r) (E 0) :=
      congrArg (fun X => -twist ((v.map (left F)).deg+r) (E X)) hz
    _ = _ := by rw [map_zero,nativeKellerEmptyExteriorTwistZero21,neg_zero]

#print axioms nativeKellerMixedZeroExtension_frontEmptyA21
#print axioms nativeKellerMixedZeroExtension_finalEmptyB21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
