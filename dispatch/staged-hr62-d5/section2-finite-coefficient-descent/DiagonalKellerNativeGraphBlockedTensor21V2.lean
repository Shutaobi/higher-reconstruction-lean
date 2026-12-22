import HigherReconstruction.DiagonalWalkNativeHochTensor31
import HigherReconstruction.DiagonalGraphTable

/-! A forbidden left-to-right arrow kills the literal native
Hochschild tensor component of the triangular graph. This works at
any occurrence and any degree, including arbitrarily long actual shapes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped TensorProduct

universe u v w t a
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

inductive NativeGraphBlocked21 :
    {x y : S ⊕ T} → NativeHochShape31 (S ⊕ T) x y → Prop where
  | atHead {x : S ⊕ T} {y : S} {z : T} (p : ℤ)
      (t : NativeHochShape31 (S ⊕ T) x (Sum.inl y)) :
      NativeGraphBlocked21 (.cons (z:=Sum.inr z) p t)
  | inTail {x y z : S ⊕ T} (p : ℤ) (t : NativeHochShape31 (S ⊕ T) x y)
      (h : NativeGraphBlocked21 t) : NativeGraphBlocked21 (.cons (z:=z) p t)

theorem nativeGraphBlockedPure_zero21 {x y : S ⊕ T}
    {s : NativeHochShape31 (S ⊕ T) x y} (h : NativeGraphBlocked21 s) :
    ∀ w : nativeHochTuple31 (glue F) s, nativeHochPureTensor31 s w = 0 := by
  induction h with
  | atHead p t =>
      rename_i a b
      intro w
      change w.1 ⊗ₜ[k] (nativeHochPureTensor31 t w.2) = 0
      rw [Table.Graph.void_zero F (s:=a) (t:=b) (i:=p) w.1, TensorProduct.zero_tmul]
  | inTail p t _ ih =>
      intro w
      change w.1 ⊗ₜ[k] (nativeHochPureTensor31 t w.2) = 0
      rw [ih w.2,TensorProduct.tmul_zero]

theorem nativeGraphBlockedTensorHom_zero21 {V : Type a} [AddCommGroup V] [Module k V]
    {x y : S ⊕ T} {s : NativeHochShape31 (S ⊕ T) x y} (h : NativeGraphBlocked21 s)
    (f : nativeHochTensor31 (glue F) s →ₗ[k] V) : f=0 := by
  apply nativeHochTensor_ext31 s
  intro w
  simp only [nativeGraphBlockedPure_zero21 F h w,map_zero]

#print axioms nativeGraphBlockedPure_zero21
#print axioms nativeGraphBlockedTensorHom_zero21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
