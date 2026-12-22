import HigherReconstruction.DiagonalKellerNativeGraphBlockedTensor21
import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21

/-! Constructive four-way decomposition of the original graph shape.
The three nonzero cases retain the exact original homogeneous shapes,
ordered degrees, and the genuine mixed slot. A return from A to B
is recorded by its blocked occurrence, not erased from the word. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

inductive NativeGraphShapeCase21 :
    {x y : S ⊕ T} → NativeHochShape31 (S ⊕ T) x y → Type (max w t) where
  | blocked {x y : S ⊕ T} {s : NativeHochShape31 (S ⊕ T) x y}
      (h : NativeGraphBlocked21 s) : NativeGraphShapeCase21 s
  | pureA {a a₁ : S} (v : NativeHochShape31 S a a₁) :
      NativeGraphShapeCase21 (nativeHochShapeMap31 (left F) v)
  | pureB {b₀ b : T} (u : NativeHochShape31 T b₀ b) :
      NativeGraphShapeCase21 (nativeHochShapeMap31 (right F) u)
  | oneP {a a₁ : S} {b₀ b : T} (v : NativeHochShape31 S a a₁) (p : ℤ)
      (u : NativeHochShape31 T b₀ b) : NativeGraphShapeCase21 (nativeGraphMixedShape21 F v p u)

def nativeGraphShapeCase21 {x y : S ⊕ T} (s : NativeHochShape31 (S ⊕ T) x y) :
    NativeGraphShapeCase21 F s := by
  induction s with
  | nil a =>
      cases a with
      | inl a => exact .pureA (.nil a)
      | inr b => exact .pureB (.nil b)
  | @cons y z p s ih =>
      cases ih with
      | blocked h => exact .blocked (.inTail p _ h)
      | pureA v =>
          cases z with
          | inl a => exact .pureA (.cons (z:=a) p v)
          | inr b => exact .blocked (.atHead (z:=b) p (nativeHochShapeMap31 (left F) v))
      | pureB u =>
          cases z with
          | inl a => exact .oneP (.nil a) p u
          | inr b => exact .pureB (.cons (z:=b) p u)
      | oneP v q u =>
          cases z with
          | inl a => exact .oneP (.cons (z:=a) p v) q u
          | inr b => exact .blocked (.atHead (z:=b) p (nativeGraphMixedShape21 F v q u))

#print axioms NativeGraphShapeCase21
#print axioms nativeGraphShapeCase21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
