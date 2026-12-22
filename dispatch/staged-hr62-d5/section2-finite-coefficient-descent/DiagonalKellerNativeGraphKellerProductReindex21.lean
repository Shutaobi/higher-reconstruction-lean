import HigherReconstruction.DiagonalKellerNativeGraphKellerDecodeRead21
import HigherReconstruction.DiagonalKellerNativeGraphKellerShapeCover21
import HigherReconstruction.DiagonalKellerNativeGraphEndpointSplit21

/-! Actual one-P product reindex of the original mixed endpoint
coefficients. It is a product, not finite-support cochains. The
inverse extends by zero only at genuinely blocked native shapes. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open Table.Walk
open scoped Classical

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,max u v,w} k S} {M : Table.{u,max u v,t} k T}
  (F : L.Embedding M)
variable {b₀ : T} {a₁ : S}

abbrev NativeGraphKellerShapeCoeff21 (r : ℤ)
    (s : NativeHochShape31 (S ⊕ T) (.inr b₀) (.inl a₁)) :=
  nativeHochTensor31 (glue F) s →ₗ[k] ((glue F).hom (.inr b₀) (.inl a₁)).X (nativeHochDeg31 s+r)

abbrev NativeGraphKellerIndexCoeffs21 (r : ℤ) (b₀ : T) (a₁ : S) :=
  ∀ I : NativeGraphKellerIndex21 b₀ a₁, NativeGraphKellerShapeCoeff21 F r (nativeGraphKellerIndexShape21 F I)

def nativeGraphKellerProductExtend21 {r : ℤ} (c : NativeGraphKellerIndexCoeffs21 F r b₀ a₁) :
    NativeGraphEndpointCoeffs21 F r (.inr b₀) (.inl a₁) :=
  fun s => if h : ∃ I : NativeGraphKellerIndex21 b₀ a₁, nativeGraphKellerIndexShape21 F I=s then
    Eq.ndrec (motive:=NativeGraphKellerShapeCoeff21 F r) (c (Classical.choose h)) (Classical.choose_spec h)
  else 0

private theorem nativeGraphKellerCoeffAlong21 {r : ℤ}
    (c : NativeGraphEndpointCoeffs21 F r (.inr b₀) (.inl a₁))
    {s t : NativeHochShape31 (S ⊕ T) (.inr b₀) (.inl a₁)} (e : s=t) :
    Eq.ndrec (motive:=NativeGraphKellerShapeCoeff21 F r) (c s) e = c t := by
  cases e
  rfl

theorem nativeGraphKellerProductExtend_read21 {r : ℤ}
    (c : NativeGraphKellerIndexCoeffs21 F r b₀ a₁) (I : NativeGraphKellerIndex21 b₀ a₁) :
    nativeGraphKellerProductExtend21 F c (nativeGraphKellerIndexShape21 F I) = c I := by
  let h : ∃ J : NativeGraphKellerIndex21 b₀ a₁,
      nativeGraphKellerIndexShape21 F J=nativeGraphKellerIndexShape21 F I := ⟨I,rfl⟩
  unfold nativeGraphKellerProductExtend21
  rw [dif_pos h]
  have e : Classical.choose h=I := nativeGraphKellerIndexShape_injective21 F b₀ a₁ (Classical.choose_spec h)
  have transport (J : NativeGraphKellerIndex21 b₀ a₁) (e : J=I)
      (d : nativeGraphKellerIndexShape21 F J=nativeGraphKellerIndexShape21 F I) :
      Eq.ndrec (motive:=NativeGraphKellerShapeCoeff21 F r) (c J) d = c I := by
    cases e
    rfl
  exact transport _ e _

theorem nativeGraphKellerProductExtend_restrict21 {r : ℤ}
    (c : NativeGraphEndpointCoeffs21 F r (.inr b₀) (.inl a₁)) :
    nativeGraphKellerProductExtend21 F (fun I => c (nativeGraphKellerIndexShape21 F I)) = c := by
  funext s
  unfold nativeGraphKellerProductExtend21
  split
  · rename_i h
    exact nativeGraphKellerCoeffAlong21 F c (Classical.choose_spec h)
  · rename_i h
    rcases nativeGraphKellerShape_cover21 F s with hb | hi
    · exact (nativeGraphBlockedTensorHom_zero21 F hb (c s)).symm
    · exact (h hi).elim

def nativeGraphKellerFixedProductEquiv21 (r : ℤ) (b₀ : T) (a₁ : S) :
    NativeGraphEndpointCoeffs21 F r (.inr b₀) (.inl a₁) ≃ₗ[k]
      NativeGraphKellerIndexCoeffs21 F r b₀ a₁ where
  toFun c I := c (nativeGraphKellerIndexShape21 F I)
  invFun := nativeGraphKellerProductExtend21 F
  left_inv := nativeGraphKellerProductExtend_restrict21 F
  right_inv c := funext (nativeGraphKellerProductExtend_read21 F c)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def nativeGraphKellerMixedProductEquiv21 (r : ℤ) :
    NativeGraphMixedCoeffs21 F r ≃ₗ[k] (∀ b₀ a₁, NativeGraphKellerIndexCoeffs21 F r b₀ a₁) :=
  LinearEquiv.piCongrRight (fun b₀ => LinearEquiv.piCongrRight (nativeGraphKellerFixedProductEquiv21 F r b₀))

#print axioms nativeGraphKellerProductExtend_read21
#print axioms nativeGraphKellerProductExtend_restrict21
#print axioms nativeGraphKellerFixedProductEquiv21
#print axioms nativeGraphKellerMixedProductEquiv21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
