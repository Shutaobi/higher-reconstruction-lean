import HigherReconstruction.DiagonalKellerNativeHochBarSideUnary21
import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21

/-! Pure A and B unary faces on the exact A ⊗ (P_F ⊗ B) operands.
The B face crosses all earlier A slots and the *unsuspended* P_F;
both preserve the actual middle factor and outside ordered corners. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedPrefixUnary21 {c a₀ a₁ a₂ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₁ a₂) (w : NativeHochShape31 S c a₀)
    (u : NativeHochShape31 T b₀ b) (m p : ℤ) :
    (nativeHochTensor31 L (nativeHochShapeAppend31 v (.cons (z:=a₁) p w)) ⊗[k]
      ((M.hom b (F.obj c)).X m ⊗[k] nativeHochTensor31 M u)) →ₗ[k]
    (nativeHochTensor31 L (nativeHochShapeAppend31 v (.cons (z:=a₁) (p+1) w)) ⊗[k]
      ((M.hom b (F.obj c)).X m ⊗[k] nativeHochTensor31 M u)) :=
  TensorProduct.map (nativeKellerBarSideUnary21 L v w 0 p) LinearMap.id

def nativeKellerMixedSuffixUnary21 {a a₁ : S} {b b₀ b₁ b₂ : T}
    (v : NativeHochShape31 S a a₁) (w : NativeHochShape31 T b₁ b₂)
    (u : NativeHochShape31 T b b₀) (m p : ℤ) :
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₂ (F.obj a)).X m ⊗[k]
      nativeHochTensor31 M (nativeHochShapeAppend31 w (.cons (z:=b₁) p u)))) →ₗ[k]
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₂ (F.obj a)).X m ⊗[k]
      nativeHochTensor31 M (nativeHochShapeAppend31 w (.cons (z:=b₁) (p+1) u)))) :=
  TensorProduct.map LinearMap.id
    (TensorProduct.map LinearMap.id (nativeKellerBarSideUnary21 M w u (nativeHochDeg31 v+m) p))

theorem nativeKellerMixedPrefixUnary_pure21 {c a₀ a₁ a₂ : S} {b₀ b : T} {m p : ℤ}
    (v : NativeHochShape31 S a₁ a₂) (w : NativeHochShape31 S c a₀) (u : NativeHochShape31 T b₀ b)
    (av : nativeHochTuple31 L v) (x : (L.hom a₀ a₁).X p)
    (aw : nativeHochTuple31 L w) (z : (M.hom b (F.obj c)).X m) (bu : nativeHochTensor31 M u) :
    nativeKellerMixedPrefixUnary21 F v w u m p
      (nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 v (.cons (z:=a₁) p w))
        (nativeHochTupleAppend31 v (.cons (z:=a₁) p w) av (x,aw)) ⊗ₜ[k] (z ⊗ₜ[k] bu)) =
    nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 v (.cons (z:=a₁) (p+1) w))
      (nativeHochTupleAppend31 v (.cons (z:=a₁) (p+1) w) av
        (-twist (nativeHochDeg31 v) ((L.hom a₀ a₁).d p x),aw)) ⊗ₜ[k] (z ⊗ₜ[k] bu) := by
  simp only [nativeKellerMixedPrefixUnary21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerBarSideUnary_pure21,zero_add]

theorem nativeKellerMixedSuffixUnary_pure21 {a a₁ : S} {b b₀ b₁ b₂ : T} {m p : ℤ}
    (v : NativeHochShape31 S a a₁) (w : NativeHochShape31 T b₁ b₂) (u : NativeHochShape31 T b b₀)
    (av : nativeHochTensor31 L v) (z : (M.hom b₂ (F.obj a)).X m)
    (bw : nativeHochTuple31 M w) (x : (M.hom b₀ b₁).X p) (bu : nativeHochTuple31 M u) :
    nativeKellerMixedSuffixUnary21 F v w u m p
      (av ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 w (.cons (z:=b₁) p u))
        (nativeHochTupleAppend31 w (.cons (z:=b₁) p u) bw (x,bu)))) =
    av ⊗ₜ[k] (z ⊗ₜ[k] nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 w (.cons (z:=b₁) (p+1) u))
      (nativeHochTupleAppend31 w (.cons (z:=b₁) (p+1) u) bw
        (-twist (nativeHochDeg31 v+m+nativeHochDeg31 w) ((M.hom b₀ b₁).d p x),bu))) := by
  simp only [nativeKellerMixedSuffixUnary21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerBarSideUnary_pure21]

#print axioms nativeKellerMixedPrefixUnary_pure21
#print axioms nativeKellerMixedSuffixUnary_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
