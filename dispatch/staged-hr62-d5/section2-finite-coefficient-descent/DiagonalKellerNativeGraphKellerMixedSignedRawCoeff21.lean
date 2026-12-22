import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedHom21
import HigherReconstruction.DiagonalKellerNativeGraphMixedCanonicalTensorD21

/-! The signed literal Keller coefficient as a read of the same old
raw representative, on each pure A/P_F/B tensor. Every changed face
can use this read at its actual index; no closure, extension or
comparison of differentials is assumed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

private theorem nativeKellerMixedRawDegreeTransport21 {b₀ : T} {a₁ : S} {r i j : ℤ}
    (f : TermsAt (glue F) r) (W : Walk (glue F) (Sum.inr b₀) (Sum.inl a₁))
    (h : W.deg+r=i) (e : i=j) :
    Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (f W h) e = f W (h.trans e) := by
  cases e
  rfl

theorem nativeKellerMixedSignedRawCoeff_read21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)
    let e := nativeGraphKellerCellOutDegree_matches21 F I q
    let hW := (congrArg (fun i : ℤ => i+(q+1))
      (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans e
    let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
    nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2) b₀ a₁ I A =
      twist (nativeHochDeg31 v) (rawCoeff31 f.val W hW) := by
  intro I A W e hW f
  let E := nativeHochActualTensorLinear31 (glue F) (q+1)
  let s := nativeGraphMixedShape21 F v p u
  let B := nativeGraphMixedTuple21 F v u x z y
  let P := nativeHochPureTensor31 (L:=glue F) s B
  let g : TermsAt (glue F) (q+1) := rawCoeff31 f.val
  let h₀ : W.deg+(q+1)=nativeHochDeg31 s+(q+1) :=
    congrArg (fun i : ℤ => i+(q+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)
  have hR : E f=R := E.apply_symm_apply R
  have hP : nativeGraphKellerMixedTensorEquiv21 F v p u A=P :=
    nativeGraphKellerMixedTensorEquiv_pure21 F v u x z y
  have hg : R (Sum.inr b₀) (Sum.inl a₁) s P = g W h₀ := by
    calc
      _ = E f (Sum.inr b₀) (Sum.inl a₁) s P :=
        congrArg (fun U : NativeHochTensorCochains31 (glue F) (q+1) =>
          U (Sum.inr b₀) (Sum.inl a₁) s P) hR.symm
      _ = g (nativeHochFill31 (glue F) s B) (by rw [nativeHochFill_deg31]) :=
        nativeHochActualTensor_read31 (q+1) f s B
      _ = _ := term_congr g (nativeGraphMixedTuple_fill21 F v u x z y)
  let get (Y : nativeHochTensor31 (glue F) s) :=
    Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (R (Sum.inr b₀) (Sum.inl a₁) s Y) e
  calc
    _ = twist (nativeHochDeg31 v) (get (nativeGraphKellerMixedTensorEquiv21 F v p u A)) :=
      nativeKellerMixedSignedHomEquiv_read21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2) I A
    _ = twist (nativeHochDeg31 v) (get P) :=
      congrArg (fun Y => twist (nativeHochDeg31 v) (get Y)) hP
    _ = twist (nativeHochDeg31 v) (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) (g W h₀) e) :=
      congrArg (fun Y => twist (nativeHochDeg31 v) (Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X) Y e)) hg
    _ = _ := congrArg (twist (nativeHochDeg31 v)) (nativeKellerMixedRawDegreeTransport21 F g W h₀ e)

#print axioms nativeKellerMixedSignedRawCoeff_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
