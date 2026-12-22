import HigherReconstruction.HRMarkedCFOriginalS2ColourFibre31

/-! Original aerial sources partition by the exact Labels.ia/oa used in
the angular boundary factor, not by an arbitrary equal-cardinality map. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels)

def cfOriginalS2Sources31 :
    Fin F.aerials.card ⊕ Fin (b+1-F.aerials.card) ≃ Fin (b+1) := by
  refine Equiv.ofBijective (Sum.elim (fun i => (L.ia i).val) (fun j => (L.oa j).val)) ?_
  constructor
  · intro x y h
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (L.ia.injective (Subtype.ext h))
      | inr j =>
        have he : (L.ia i).val = (L.oa j).val := h
        exact ((L.oa j).property (he ▸ (L.ia i).property)).elim
    | inr i =>
      cases y with
      | inl j =>
        have he : (L.ia j).val = (L.oa i).val := h.symm
        exact ((L.oa i).property (he ▸ (L.ia j).property)).elim
      | inr j => exact congrArg Sum.inr (L.oa.injective (Subtype.ext h))
  · intro i
    by_cases h : i ∈ F.aerials
    · exact ⟨.inl (L.ia.symm ⟨i,h⟩),congrArg Subtype.val (L.ia.apply_symm_apply ⟨i,h⟩)⟩
    · exact ⟨.inr (L.oa.symm ⟨i,h⟩),congrArg Subtype.val (L.oa.apply_symm_apply ⟨i,h⟩)⟩

theorem cfOriginalS2Sources_inner31 (i : Fin F.aerials.card) :
    (cfOriginalS2Sources31 F L) (.inl i) = (L.ia i).val := rfl

theorem cfOriginalS2Sources_outer31 (i : Fin (b+1-F.aerials.card)) :
    (cfOriginalS2Sources31 F L) (.inr i) = (L.oa i).val := rfl

#print axioms cfOriginalS2Sources31
#print axioms cfOriginalS2Sources_inner31
#print axioms cfOriginalS2Sources_outer31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
