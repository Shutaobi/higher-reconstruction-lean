import HigherReconstruction.DiagonalSection31CFOriginalARRTWCanonicalParentConjugate31

/-! The finite reflected index type of the actual maximal children
of a single original Type-II parent. The involution is induced by
the original doubled-label σ and greatest proper membership, not
declared on an independent enumeration. The scalar radius index
will use one orbit of this equivalence, not two child copies. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

abbrev CF31ARRTWNativeChildrenAt31 (w₀ : CF31ARRTWEllipsoidProduct31 b n)
    (P : Finset (CFDoubleLabels31 b n)) :=
  ↥(cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P)

private theorem cf31ARRTWCanonicalChild_mapMemInvariant31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : Finset (CFDoubleLabels31 b n))
    (inv : P.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P)
    (C : CF31ARRTWNativeChildrenAt31 w₀ P) :
    C.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding ∈
      cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) P := by
  let f := (cf31ARRTWDoubledConjugate31 b n).toEmbedding
  have h := cf31ARRTWCanonicalChild_memConjugate31 w₀ hw₀ P C.val C.property
  change C.val.map f ∈ cf31ARRTWOriginalChildren31 (cf31ARRTWCanonicalNestedFamily31 w₀) (P.map f) at h
  rw [inv] at h
  exact h

def cf31ARRTWNativeChildReflection31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : Finset (CFDoubleLabels31 b n))
    (inv : P.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P) :
    CF31ARRTWNativeChildrenAt31 w₀ P ≃ CF31ARRTWNativeChildrenAt31 w₀ P where
  toFun C := ⟨C.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding,
    cf31ARRTWCanonicalChild_mapMemInvariant31 w₀ hw₀ P inv C⟩
  invFun C := ⟨C.val.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding,
    cf31ARRTWCanonicalChild_mapMemInvariant31 w₀ hw₀ P inv C⟩
  left_inv C := Subtype.ext (cf31ARRTWDoubleConjugate_finset_involutive31 C.val)
  right_inv C := Subtype.ext (cf31ARRTWDoubleConjugate_finset_involutive31 C.val)

theorem cf31ARRTWNativeChildReflection_involutive31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : Finset (CFDoubleLabels31 b n))
    (inv : P.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P) :
    Function.Involutive (cf31ARRTWNativeChildReflection31 w₀ hw₀ P inv) :=
  fun C => Subtype.ext (cf31ARRTWDoubleConjugate_finset_involutive31 C.val)

theorem cf31ARRTWNativeChildReflection_card31
    (w₀ : CF31ARRTWEllipsoidProduct31 b n) (hw₀ : w₀ ∈ cf31ARRTWOpenEllipsoidClosure31 b n)
    (P : Finset (CFDoubleLabels31 b n))
    (inv : P.map (cf31ARRTWDoubledConjugate31 b n).toEmbedding = P)
    (C : CF31ARRTWNativeChildrenAt31 w₀ P) :
    (cf31ARRTWNativeChildReflection31 w₀ hw₀ P inv C).val.card = C.val.card := Finset.card_map _

#print axioms cf31ARRTWNativeChildReflection31
#print axioms cf31ARRTWNativeChildReflection_involutive31
#print axioms cf31ARRTWNativeChildReflection_card31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
