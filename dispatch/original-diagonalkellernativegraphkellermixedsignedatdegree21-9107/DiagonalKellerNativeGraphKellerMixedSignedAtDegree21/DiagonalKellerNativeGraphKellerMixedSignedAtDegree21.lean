import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedSignedRawCoeff21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedOutputD21

/-! Match a signed Keller coefficient and its output unary term to
the same old raw value at the required homogeneous degree. The
explicit Eq.ndrec is the real output-degree change of a face; no
replacement of the underlying Walk or output dg module is used. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeKellerMixedSignedRawCoeff_atDegree21 {a a₁ : S} {b₀ b : T} {p q n : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u)
    (E : nativeGraphKellerCellOutDegree21 (⟨a,b,v,p,u⟩ : NativeGraphKellerIndex21 b₀ a₁) q=n) :
    let I : NativeGraphKellerIndex21 b₀ a₁ := ⟨a,b,v,p,u⟩
    let A : NativeGraphKellerCellInput21 F I :=
      nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)
    let e := nativeGraphKellerCellOutDegree_matches21 F I q
    let hW := ((congrArg (fun i : ℤ => i+(q+1))
      (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans e).trans E
    let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
    Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
      (nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2) b₀ a₁ I A) E =
      twist (nativeHochDeg31 v) (rawCoeff31 f.val W hW) := by
  cases E
  exact nativeKellerMixedSignedRawCoeff_read21 F R v u x z y

theorem nativeKellerMixedSignedOutputD_match21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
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
    let C := nativeKellerMixedSignedHomEquiv21 F q ((nativeGraphEndpointSplit21 F (q+1) R).2.2)
    nativeKellerMixedOutputD21 F q C b₀ a₁ I A =
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        ((M.hom b₀ (F.obj a₁)).d (nativeGraphKellerCellOutDegree21 I q)
          (twist (nativeHochDeg31 v) (rawCoeff31 f.val W hW)))
        (nativeKellerMixedOutputDegree21 I q) := by
  intro I A W e hW f C
  have hC : C b₀ a₁ I A = twist (nativeHochDeg31 v) (rawCoeff31 f.val W hW) :=
    nativeKellerMixedSignedRawCoeff_read21 F R v u x z y
  exact (nativeKellerMixedOutputD_read21 F q C I A).trans
    (congrArg (fun Y : (M.hom b₀ (F.obj a₁)).X (nativeGraphKellerCellOutDegree21 I q) =>
      Eq.ndrec (motive:=(M.hom b₀ (F.obj a₁)).X)
        ((M.hom b₀ (F.obj a₁)).d (nativeGraphKellerCellOutDegree21 I q) Y)
        (nativeKellerMixedOutputDegree21 I q)) hC)

#print axioms nativeKellerMixedSignedRawCoeff_atDegree21
#print axioms nativeKellerMixedSignedOutputD_match21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
