import HigherReconstruction.DiagonalKellerNativeHochBarInternalMerge21
import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21

/-! The two internal side faces on the actual Keller A ⊗ (P_F ⊗ B)
tensor. The A face sees zero degree before the A word. The B face sees
the entire A word and the *unsuspended* degree of P_F. Both preserve
the ordered outside corners and keep the middle letter unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower DiagonalWeights Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T} (F : L.Embedding M)

def nativeKellerMixedPrefixMerge21 {c a₀ a₁ a₂ a₃ : S} {b₀ b : T}
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀)
    (u : NativeHochShape31 T b₀ b) (m p j : ℤ) :
    (nativeHochTensor31 L (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w))) ⊗[k]
      ((M.hom b (F.obj c)).X m ⊗[k] nativeHochTensor31 M u)) →ₗ[k]
    (nativeHochTensor31 L (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w)) ⊗[k]
      ((M.hom b (F.obj c)).X m ⊗[k] nativeHochTensor31 M u)) :=
  TensorProduct.map (nativeKellerBarInternalMerge21 L v w 0 p j) LinearMap.id

def nativeKellerMixedSuffixMerge21 {a a₁ : S} {b b₀ b₁ b₂ b₃ : T}
    (v : NativeHochShape31 S a a₁) (w : NativeHochShape31 T b₂ b₃)
    (u : NativeHochShape31 T b b₀) (m p j : ℤ) :
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₃ (F.obj a)).X m ⊗[k]
      nativeHochTensor31 M (nativeHochShapeAppend31 w (.cons (z:=b₂) p (.cons (z:=b₁) j u))))) →ₗ[k]
    (nativeHochTensor31 L v ⊗[k] ((M.hom b₃ (F.obj a)).X m ⊗[k]
      nativeHochTensor31 M (nativeHochShapeAppend31 w (.cons (z:=b₂) (p+j) u)))) :=
  TensorProduct.map LinearMap.id
    (TensorProduct.map LinearMap.id (nativeKellerBarInternalMerge21 M w u (nativeHochDeg31 v+m) p j))

theorem nativeKellerMixedPrefixMerge_pure21 {c a₀ a₁ a₂ a₃ : S} {b₀ b : T} {m p j : ℤ}
    (v : NativeHochShape31 S a₂ a₃) (w : NativeHochShape31 S c a₀) (u : NativeHochShape31 T b₀ b)
    (av : nativeHochTuple31 L v) (x : (L.hom a₁ a₂).X p) (y : (L.hom a₀ a₁).X j)
    (aw : nativeHochTuple31 L w) (z : (M.hom b (F.obj c)).X m) (bu : nativeHochTensor31 M u) :
    nativeKellerMixedPrefixMerge21 F v w u m p j
      (nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)))
        (nativeHochTupleAppend31 v (.cons (z:=a₂) p (.cons (z:=a₁) j w)) av (x,(y,aw)))
        ⊗ₜ[k] (z ⊗ₜ[k] bu)) =
    nativeHochPureTensor31 (L:=L) (nativeHochShapeAppend31 v (.cons (z:=a₂) (p+j) w))
      (nativeHochTupleAppend31 v (.cons (z:=a₂) (p+j) w) av
        (twist (nativeHochDeg31 v+(p-1)) (L.m (rfl : p+j=p+j) x y),aw)) ⊗ₜ[k] (z ⊗ₜ[k] bu) := by
  simp only [nativeKellerMixedPrefixMerge21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerBarInternalMerge_pure21,zero_add]

theorem nativeKellerMixedSuffixMerge_pure21 {a a₁ : S} {b b₀ b₁ b₂ b₃ : T} {m p j : ℤ}
    (v : NativeHochShape31 S a a₁) (w : NativeHochShape31 T b₂ b₃) (u : NativeHochShape31 T b b₀)
    (av : nativeHochTensor31 L v) (z : (M.hom b₃ (F.obj a)).X m)
    (bw : nativeHochTuple31 M w) (x : (M.hom b₁ b₂).X p) (y : (M.hom b₀ b₁).X j)
    (bu : nativeHochTuple31 M u) :
    nativeKellerMixedSuffixMerge21 F v w u m p j
      (av ⊗ₜ[k] (z ⊗ₜ[k]
        nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 w (.cons (z:=b₂) p (.cons (z:=b₁) j u)))
          (nativeHochTupleAppend31 w (.cons (z:=b₂) p (.cons (z:=b₁) j u)) bw (x,(y,bu))))) =
    av ⊗ₜ[k] (z ⊗ₜ[k]
      nativeHochPureTensor31 (L:=M) (nativeHochShapeAppend31 w (.cons (z:=b₂) (p+j) u))
        (nativeHochTupleAppend31 w (.cons (z:=b₂) (p+j) u) bw
          (twist ((nativeHochDeg31 v+m)+nativeHochDeg31 w+(p-1)) (M.m (rfl : p+j=p+j) x y),bu))) := by
  simp only [nativeKellerMixedSuffixMerge21,TensorProduct.map_tmul,LinearMap.id_apply,
    nativeKellerBarInternalMerge_pure21]

#print axioms nativeKellerMixedPrefixMerge_pure21
#print axioms nativeKellerMixedSuffixMerge_pure21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
