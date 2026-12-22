import HROriginalKMRelativeOpenCoverCartesian

/-! A known affine restriction is the global restriction if no point
over the selected base open lies solely in the other charts. Range
comparison is only used to show that a morphism of open immersions is
an isomorphism onto the actual preimage, not to prove equality of
general scheme morphisms from equality of points. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalFirstWireOffOneChart

open HROriginalKMRelativeOpenCoverRanges HROriginalKMRelativeOpenCoverCartesian
universe u
variable {A X Z T : Scheme.{u}} (j : A ⟶ X) (p : X ⟶ Z) (q : T ⟶ Z) (r : T ⟶ A)
variable [IsOpenImmersion j] [IsOpenImmersion q]

theorem oneChart_fullPrincipalPullback
    (h : IsPullback r (𝟙 T) (j ≫ p) q)
    (hsub : p.base ⁻¹' Set.range q.base ⊆ Set.range j.base) :
    IsPullback (r ≫ j) (𝟙 T) p q := by
  letI : IsOpenImmersion r := open_real_left_pullback h
  have hw : (r ≫ j) ≫ p = (𝟙 T) ≫ q := by rw [Category.assoc, h.w]
  refine openCartesian_of_range (r ≫ j) (𝟙 T) hw ?_
  ext x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    have he : p.base ((r ≫ j).base y) = q.base y := by
      simpa only [Scheme.comp_base_apply, Category.id_comp] using congrArg (fun f : T ⟶ Z => f.base y) hw
    exact he.symm.trans (congrArg p.base hy)
  · intro hx
    obtain ⟨y, hy⟩ := hsub hx
    have hy' : y ∈ (j ≫ p).base ⁻¹' Set.range q.base := by
      change p.base (j.base y) ∈ Set.range q.base
      rwa [hy]
    rw [← range_real_left_pullback h] at hy'
    obtain ⟨z, hz⟩ := hy'
    exact ⟨z, by rw [Scheme.comp_base_apply, hz, hy]⟩

#print axioms oneChart_fullPrincipalPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalFirstWireOffOneChart
