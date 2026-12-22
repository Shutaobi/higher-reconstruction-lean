import HigherReconstruction.DiagonalKellerLiteralMixedAPBSlotLinear21
import Mathlib.LinearAlgebra.PiTensorProduct

/-! Multilinear tensor descent of the actual three-letter A–P_F–B
coefficient, with the very same endpoint and degree roster. It is
not a claim about every length, a relative quotient, or a differential. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Graph
open DiagonalTower Table.Walk
open scoped TensorProduct

universe u v w t
variable {k : Type u} [Field k] {S : Type w} {T : Type t}
  {L : Table.{u,v,w} k S} {M : Table.{u,v,t} k T}
  (F : L.Embedding M) (a₀ a₁ : S) (b₀ b₁ : T) (p q d : ℤ)

local notation "E" => literalMixedAPBSlot21 F a₀ a₁ b₀ b₁ p q d
local notation "packed" => literalMixedAPBPack21 F a₀ a₁ b₀ b₁ p q d

attribute [local instance] literalMixedAPBSlotAdd21 literalMixedAPBSlotModule21

private def apbCanonicalDec21 : DecidableEq (Fin 3) := inferInstance

def literalMixedAPBMultilinear21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f)
    (h : p-1+(q-1+(d-1))+r=n) : MultilinearMap k E (((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n) where
  toFun xs := f (packed xs) (n:=n) (by rw [literalMixedAPBPack_degree21]; exact h)
  map_update_add' xs i x y := by
    rename_i D
    have eqD : D = apbCanonicalDec21 := Subsingleton.elim _ _
    subst D
    obtain ⟨e,he⟩ := literalMixedAPB_update_linear21 F a₀ a₁ b₀ b₁ p q d f hf xs h i
    simp only [he,map_add]
  map_update_smul' xs i c x := by
    rename_i D
    have eqD : D = apbCanonicalDec21 := Subsingleton.elim _ _
    subst D
    obtain ⟨e,he⟩ := literalMixedAPB_update_linear21 F a₀ a₁ b₀ b₁ p q d f hf xs h i
    simp only [he,map_smul]

def literalMixedAPBTensorLift21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f)
    (h : p-1+(q-1+(d-1))+r=n) : (⨂[k] i, E i) →ₗ[k] ((glue F).hom (Sum.inr b₀) (Sum.inl a₁)).X n :=
  PiTensorProduct.lift (literalMixedAPBMultilinear21 F a₀ a₁ b₀ b₁ p q d f hf h)

theorem literalMixedAPBTensorLift_tprod21 {r n : ℤ}
    (f : TermsAt (glue F) r) (hf : Table.Walk.Multilinear f)
    (h : p-1+(q-1+(d-1))+r=n) (xs : ∀ i, E i) :
    literalMixedAPBTensorLift21 F a₀ a₁ b₀ b₁ p q d f hf h (PiTensorProduct.tprod k xs) =
      f (packed xs) (n:=n) (by rw [literalMixedAPBPack_degree21]; exact h) := by
  change _ = literalMixedAPBMultilinear21 F a₀ a₁ b₀ b₁ p q d f hf h xs
  simp only [literalMixedAPBTensorLift21,PiTensorProduct.lift_tprod]

#print axioms literalMixedAPBMultilinear21
#print axioms literalMixedAPBTensorLift21
#print axioms literalMixedAPBTensorLift_tprod21
end HigherReconstruction.PointRecovery.Morita.Table.Graph
end
