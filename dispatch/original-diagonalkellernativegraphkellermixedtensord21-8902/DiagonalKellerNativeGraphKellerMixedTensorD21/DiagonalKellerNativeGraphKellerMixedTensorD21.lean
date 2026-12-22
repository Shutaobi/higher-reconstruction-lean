import HigherReconstruction.DiagonalKellerNativeGraphMixedCanonicalTensorD21
import HigherReconstruction.DiagonalKellerNativeGraphKellerMixedTensor21

/-! Read the actual graph differential on the literal Keller
A-prefix / unsuspended P_F / B-suffix tensor. The graph input
cochain has degree q+1 when the two-sided bar degree is q.
This reads the old signed Walk differential; it does not yet
identify the separately totalized two-sided differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

theorem nativeGraphKellerMixedTensorD_read21 {a a₁ : S} {b₀ b : T} {p q : ℤ}
    (R : NativeHochTensorCochains31 (glue F) (q+1))
    (v : NativeHochShape31 S a a₁) (u : NativeHochShape31 T b₀ b)
    (x : nativeHochTuple31 L v) (z : (M.hom b (F.obj a)).X p) (y : nativeHochTuple31 M u) :
    let s := nativeGraphMixedShape21 F v p u
    let W := literalMixedGraphWalk21 F (nativeHochFill31 L v x) z (nativeHochFill31 M u y)
    let A := nativeHochPureTensor31 (L:=L) v x ⊗ₜ[k]
      (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) u y)
    let n := (nativeHochDeg31 v+(p+nativeHochDeg31 u))+(q+1)
    let f := (nativeHochActualTensorLinear31 (glue F) (q+1)).symm R
    let e : nativeHochDeg31 s+((q+1)+1)=n := by
      dsimp only [s,n]
      rw [nativeGraphMixedShape_degree21]
      omega
    Eq.ndrec (motive:=fun i : ℤ => ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X i)
      (((nativeHochActualTensorCochain31 (glue F)).d (q+1) R) (Sum.inr b₀) (Sum.inl a₁) s
        (nativeGraphKellerMixedTensorEquiv21 F v p u A)) e =
    rawCoeff31 (rawDiff31 (glue F) (q+1) f.val) W
      ((congrArg (fun i : ℤ => i+((q+1)+1)) (nativeGraphMixedCanonical_read_degree21 F v u x z y)).trans e) := by
  intro s W A n f e
  dsimp only [A]
  rw [nativeGraphKellerMixedTensorEquiv_pure21]
  exact nativeGraphMixedCanonicalTensorD_raw21 F R v u x z y e

#print axioms nativeGraphKellerMixedTensorD_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
