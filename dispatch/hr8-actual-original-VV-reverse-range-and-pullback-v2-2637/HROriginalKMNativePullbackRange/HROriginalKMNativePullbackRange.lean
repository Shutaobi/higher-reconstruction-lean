import HROriginalKMOpenIntersection

/-! The preimage description of the native pullback of an open
immersion, with first and second projection readbacks kept explicit. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u
variable {A B C W : Scheme.{u}} {p : A ⟶ C} {q : B ⟶ C} [IsOpenImmersion q]
variable {a : W ⟶ A} {b : W ⟶ B}

theorem nativePullback_range (h : IsPullback a b p q) :
    Set.range a.base = p.base ⁻¹' Set.range q.base := by
  let e := h.isoPullback
  have hf : e.hom ≫ pullback.fst p q = a := h.isoPullback_hom_fst
  have hi : e.inv ≫ a = pullback.fst p q := h.isoPullback_inv_fst
  calc
    _ = Set.range (pullback.fst p q).base := by
      ext y
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨e.hom.base z, by rwa [← Scheme.comp_base_apply, hf]⟩
      · rintro ⟨z, hz⟩
        exact ⟨e.inv.base z, by rwa [← Scheme.comp_base_apply, hi]⟩
    _ = _ := IsOpenImmersion.range_pullback_fst_of_right q p

theorem nativePullback_from_preimage [IsOpenImmersion a] (hw : a ≫ p = b ≫ q)
    (ha : Set.range a.base = p.base ⁻¹' Set.range q.base) : IsPullback a b p q := by
  let e := IsOpenImmersion.isoOfRangeEq a (pullback.fst p q)
    (ha.trans (IsOpenImmersion.range_pullback_fst_of_right q p).symm)
  have ef : e.hom ≫ pullback.fst p q = a := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have es : e.hom ≫ pullback.snd p q = b := by
    apply (cancel_mono q).mp
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, ef, hw]
  exact IsPullback.of_iso_pullback ⟨hw⟩ e ef es

#print axioms nativePullback_range
#print axioms nativePullback_from_preimage
end AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
