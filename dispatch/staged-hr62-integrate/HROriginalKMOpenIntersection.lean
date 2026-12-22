import Mathlib.AlgebraicGeometry.Gluing

/-!
# Scheme-theoretic intersections of original chart opens

An actual computed chart overlap needs its two arrow factorizations, its open
immersion into the common scheme, and its exact open range. These determine
the pullback of the two chart inclusions. Equalities of rings without their
maps to the common scheme cannot supply this result.
-/

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.HROriginalKMOpenIntersection

universe u

noncomputable section

variable {L M N X : Scheme.{u}}

theorem isPullback_of_actual_range
    (f : N ⟶ L) (g : N ⟶ M) (j : L ⟶ X) (k : M ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k] [IsOpenImmersion (f ≫ j)]
    (h : f ≫ j = g ≫ k) (hRange : (f ≫ j).opensRange = j.opensRange ⊓ k.opensRange) :
    IsPullback f g j k := by
  let E : N ≅ ((j.opensRange ⊓ k.opensRange : X.Opens) : Scheme.{u}) :=
    (f ≫ j).isoOpensRange ≪≫ X.isoOfEq hRange
  have hE : E.hom ≫ (j.opensRange ⊓ k.opensRange).ι = f ≫ j := by
    simp [E, Category.assoc]
  have hEl : E.inv ≫ f ≫ j = (j.opensRange ⊓ k.opensRange).ι := by
    rw [← hE, E.inv_hom_id_assoc]
  have hEr : E.inv ≫ g ≫ k = (j.opensRange ⊓ k.opensRange).ι := by
    rw [← h, hEl]
  refine (isPullback_opens_inf j.opensRange k.opensRange).of_iso E.symm j.isoOpensRange.symm
    k.isoOpensRange.symm (Iso.refl X) ?_ ?_ ?_ ?_
  · rw [← cancel_mono j]
    simp [Category.assoc, hEl]
  · rw [← cancel_mono k]
    simp [Category.assoc, hEr]
  · simp
  · simp

theorem limit_of_actual_range
    (f : N ⟶ L) (g : N ⟶ M) (j : L ⟶ X) (k : M ⟶ X)
    [IsOpenImmersion j] [IsOpenImmersion k] [IsOpenImmersion (f ≫ j)]
    (h : f ≫ j = g ≫ k) (hRange : (f ≫ j).opensRange = j.opensRange ⊓ k.opensRange) :
    IsLimit (PullbackCone.mk f g h) :=
  (isPullback_of_actual_range f g j k h hRange).isLimit

end

end AlgebraicGeometry.Scheme.HROriginalKMOpenIntersection

#print axioms AlgebraicGeometry.Scheme.HROriginalKMOpenIntersection.isPullback_of_actual_range
#print axioms AlgebraicGeometry.Scheme.HROriginalKMOpenIntersection.limit_of_actual_range
