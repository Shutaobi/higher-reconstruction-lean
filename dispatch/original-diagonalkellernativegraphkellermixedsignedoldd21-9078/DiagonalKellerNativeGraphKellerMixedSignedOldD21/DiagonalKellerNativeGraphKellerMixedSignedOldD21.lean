import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedHom21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedTensorD21

/-! The signed Keller reader of the old actual graph d on the very
same pure A/P_F/B tensor. This is a literal read of the old side
of the comparison, not a definition or a comparison of d_Keller.
For the comparison to the mixed block, R is the original mixed
zero extension, since pure blocks can have connecting terms. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeKellerMixedSignedOldD_read21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)
    let e := nativeGraphKellerCellOutDegree_matches21 F I (q+1)
    let hW := (congrArg (fun i : ℤ => i+((q+1)+1))
      (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans e
    let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
    let D := (nativeHochActualTensorCochain31 (glue F)).d (q+1) R
    nativeKellerMixedSignedHomEquiv21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) b₀ a₁ I A =
      twist (nativeHochDeg31 v) (rawCoeff31 (rawDiff31 (glue F) (q+1) f.val) W hW) := by
  intro I A W e hW f D
  have hd :
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        (D (Sum.inr b₀) (Sum.inl a₁) (nativeGraphMixedShape21 F v p u)
          (nativeGraphKellerMixedTensorEquiv21 F v p u A)) e =
      rawCoeff31 (rawDiff31 (glue F) (q+1) f.val) W hW :=
    nativeGraphKellerMixedTensorD_read21 F (q:=q) R v u x z y
  calc
    _ = twist (nativeHochDeg31 v)
        (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
          (D (Sum.inr b₀) (Sum.inl a₁) (nativeGraphMixedShape21 F v p u)
            (nativeGraphKellerMixedTensorEquiv21 F v p u A)) e) :=
      nativeKellerMixedSignedHomEquiv_read21 F (q+1) ((nativeGraphEndpointSplit21 F ((q+1)+1) D).2.2) I A
    _ = _ := congrArg (twist (nativeHochDeg31 v)) hd

#print axioms nativeKellerMixedSignedOldD_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
