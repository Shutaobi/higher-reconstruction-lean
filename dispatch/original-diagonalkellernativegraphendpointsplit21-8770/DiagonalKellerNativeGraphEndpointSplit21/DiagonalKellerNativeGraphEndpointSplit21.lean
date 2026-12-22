import HigherReconstruction.DiagonalWalkNativeHochTensorEquiv31
import HigherReconstruction.DiagonalGraphTable

/-! Actual native Hochschild coefficients of the original triangular
graph split by ordered pair of endpoint colors. A left-to-right
coefficient is zero because its output module is the literal empty
graph edge. No differential or shape normal form is needed here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)

abbrev NativeGraphEndpointCoeffs21 (r : ℤ) (x y : S ⊕ T) :=
  ∀ s : NativeHochShape31 (S ⊕ T) x y,
    nativeHochTensor31 (glue F) s →ₗ[k] ((glue F).hom x y).X (nativeHochDeg31 s+r)

abbrev NativeGraphLeftCoeffs21 (r : ℤ) :=
  ∀ a a' : S, NativeGraphEndpointCoeffs21 F r (.inl a) (.inl a')

abbrev NativeGraphRightCoeffs21 (r : ℤ) :=
  ∀ b b' : T, NativeGraphEndpointCoeffs21 F r (.inr b) (.inr b')

abbrev NativeGraphMixedCoeffs21 (r : ℤ) :=
  ∀ b : T, ∀ a : S, NativeGraphEndpointCoeffs21 F r (.inr b) (.inl a)

theorem nativeGraphForbiddenEndpoint_coeff_zero21 {r : ℤ}
    (f : NativeHochTensorCochains31 (glue F) r) (a : S) (b : T)
    (s : NativeHochShape31 (S ⊕ T) (.inl a) (.inr b)) :
    f (.inl a) (.inr b) s = 0 := by
  apply LinearMap.ext
  intro z
  exact Table.Graph.void_zero F (s:=a) (t:=b) (i:=nativeHochDeg31 s+r)
    (f (.inl a) (.inr b) s z)

def nativeGraphEndpointSplit21 (r : ℤ) :
    NativeHochTensorCochains31 (glue F) r ≃ₗ[k]
      NativeGraphLeftCoeffs21 F r × (NativeGraphRightCoeffs21 F r × NativeGraphMixedCoeffs21 F r) where
  toFun f := (fun a a' => f (.inl a) (.inl a'),
    (fun b b' => f (.inr b) (.inr b'), fun b a => f (.inr b) (.inl a)))
  invFun E x y :=
    match x,y with
    | .inl a,.inl a' => E.1 a a'
    | .inl _,.inr _ => fun _ => 0
    | .inr b,.inr b' => E.2.1 b b'
    | .inr b,.inl a => E.2.2 b a
  left_inv f := by
    funext x y s
    cases x with
    | inl a =>
      cases y with
      | inl a' => rfl
      | inr b => exact (nativeGraphForbiddenEndpoint_coeff_zero21 F f a b s).symm
    | inr b => cases y <;> rfl
  right_inv E := by
    rcases E with ⟨A,B,C⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem nativeGraphEndpointSplit_symm_mixed21 {r : ℤ}
    (A : NativeGraphLeftCoeffs21 F r) (B : NativeGraphRightCoeffs21 F r)
    (C : NativeGraphMixedCoeffs21 F r) (b : T) (a : S) :
    (nativeGraphEndpointSplit21 F r).symm (A,(B,C)) (.inr b) (.inl a) = C b a := rfl

#print axioms nativeGraphForbiddenEndpoint_coeff_zero21
#print axioms nativeGraphEndpointSplit21
#print axioms nativeGraphEndpointSplit_symm_mixed21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
