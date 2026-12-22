import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21
import HigherReconstruction.DiagonalWalkActualTensorDFaces31

/-! The original native tensor differential on the canonical one-P
shape, read in the exact filled Walk without rebuilding the shape
from that Walk. This accepts every actual tensor cochain, so it can
read both pure endpoint zero extensions without a new representative. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeGraphMixedCanonical_read_degree21 {a a₁ : S} {b₀ b : T} {p : ℤ}
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    (literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)).deg =
      nativeHochDeg31 (nativeGraphMixedShape21 F v p u) :=
  (congrArg Walk.deg (nativeGraphMixedTuple_fill21 F v u x z y)).symm.trans
    (nativeHochFill_deg31 (nativeGraphMixedShape21 F v p u) (nativeGraphMixedTuple21 F v u x z y))

theorem nativeGraphMixedCanonicalTensorD_raw21 {a a₁ : S} {b₀ b : T} {p r n : ℤ}
    (R : NativeHochTensorCochains31 (glue F) r)
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u)
    (e : nativeHochDeg31 (nativeGraphMixedShape21 F v p u)+(r+1)=n) :
    let s := nativeGraphMixedShape21 F v p u
    let A := nativeGraphMixedTuple21 F v u x z y
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)
    let f := (nativeHochActualTensorLinear31 (glue F) r).symm R
    Eq.ndrec (motive:=fun i : ℤ => ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X i)
      (((nativeHochActualTensorCochain31 (glue F)).d r R) (Sum.inr b₀) (Sum.inl a₁) s
        (nativeHochPureTensor31 s A)) e =
      rawCoeff31 (rawDiff31 (glue F) r f.val) W
        ((congrArg (fun i : ℤ => i+(r+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans e) := by
  intro s A W f
  let E := nativeHochActualTensorLinear31 (glue F) r
  have hR : E f=R := E.apply_symm_apply R
  let C (i : ℤ) := ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X i
  let D (U : NativeHochTensorCochains31 (glue F) r) : C n :=
    Eq.ndrec (motive:=C)
      (((nativeHochActualTensorCochain31 (glue F)).d r U) (Sum.inr b₀) (Sum.inl a₁) s
        (nativeHochPureTensor31 s A)) e
  change D R = _
  calc
    _ = D (E f) := congrArg D hR.symm
    _ = rawCoeff31 (rawDiff31 (glue F) r f.val) (nativeHochFill31 (glue F) s A)
        (by rw [nativeHochFill_deg31];exact e) := nativeHochActualTensorD_raw31 f s A e
    _ = _ := term_congr (rawCoeff31 (rawDiff31 (glue F) r f.val))
      (nativeGraphMixedTuple_fill21 F v u x z y)

#print axioms nativeGraphMixedCanonical_read_degree21
#print axioms nativeGraphMixedCanonicalTensorD_raw21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
