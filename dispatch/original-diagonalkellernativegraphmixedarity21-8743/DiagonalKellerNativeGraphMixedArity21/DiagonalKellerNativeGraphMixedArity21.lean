import HigherReconstruction.DiagonalKellerNativeGraphMixedShape21
import HigherReconstruction.DiagonalWalkNativeHochArityGaugeInTensor31

/-! The exact same native one-P shape adds one to ordinary Hochschild
arity. Its known tensor gauge sees graph arity and graph degree drop
together when the single mixed slot is left unsuspended. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalWeights Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}

private theorem nativeGraphShapeMap_length21 (E : L.Embedding M) {x y : S}
    (s : NativeHochShape31 S x y) :
    nativeHochLength31 (nativeHochShapeMap31 E s) = nativeHochLength31 s := by
  induction s with
  | nil => rfl
  | cons p s ih => exact congrArg (·+1) ih

private theorem nativeGraphShapeAppend_length21 {x y z : S} (v : NativeHochShape31 S y z)
    (u : NativeHochShape31 S x y) :
    nativeHochLength31 (nativeHochShapeAppend31 v u) =
      nativeHochLength31 v + nativeHochLength31 u := by
  induction v with
  | nil => exact (zero_add _).symm
  | cons p v ih =>
      change nativeHochLength31 (nativeHochShapeAppend31 v u)+1 =
        (nativeHochLength31 v+1)+nativeHochLength31 u
      rw [ih]
      omega

variable (F : L.Embedding M) {a a₁ : S} {b₀ b : T}

theorem nativeGraphMixedShape_length21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) :
    nativeHochLength31 (nativeGraphMixedShape21 F v p u) =
      nativeHochLength31 v + nativeHochLength31 u + 1 := by
  calc
    _ = nativeHochLength31 (nativeHochShapeMap31 (left F) v) +
        (nativeHochLength31 (nativeHochShapeMap31 (right F) u)+1) :=
      nativeGraphShapeAppend_length21 (nativeHochShapeMap31 (left F) v)
        (.cons (z:=Sum.inl a) p (nativeHochShapeMap31 (right F) u))
    _ = _ := by rw [nativeGraphShapeMap_length21,nativeGraphShapeMap_length21,add_assoc]

theorem nativeGraphMixedArityGauge_exponent21 (v : NativeHochShape31 S a a₁) (p : ℤ)
    (u : NativeHochShape31 T b₀ b) (r : ℤ) :
    r-(nativeHochLength31 (nativeGraphMixedShape21 F v p u) : ℤ) =
      (r-1)-((nativeHochLength31 v+nativeHochLength31 u : ℕ) : ℤ) := by
  rw [nativeGraphMixedShape_length21,Nat.cast_add,Nat.cast_one]
  omega

theorem nativeGraphMixedTensorArityGauge_read21 {r : ℤ} (R : NativeHochTensorCochains31 (glue F) r)
    (v : NativeHochShape31 S a a₁) (p : ℤ) (u : NativeHochShape31 T b₀ b)
    (z : nativeHochTuple31 (glue F) (nativeGraphMixedShape21 F v p u)) :
    let s := nativeGraphMixedShape21 F v p u
    nativeHochTensorArityGauge31 (glue F) r R (Sum.inr b₀) (Sum.inl a₁) s
        (nativeHochPureTensor31 s z) =
      twist ((r-1)-((nativeHochLength31 v+nativeHochLength31 u : ℕ) : ℤ))
        (R (Sum.inr b₀) (Sum.inl a₁) s (nativeHochPureTensor31 s z)) := by
  intro s
  exact (nativeHochTensorArityGauge_pure31 R s z).trans
    (congrArg (fun j => twist j (R (Sum.inr b₀) (Sum.inl a₁) s (nativeHochPureTensor31 s z)))
      (nativeGraphMixedArityGauge_exponent21 F v p u r))

#print axioms nativeGraphMixedShape_length21
#print axioms nativeGraphMixedArityGauge_exponent21
#print axioms nativeGraphMixedTensorArityGauge_read21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
