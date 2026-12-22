import HigherReconstruction.HR67SameFGenericFromOpenIso

/-! The original fraction lift is the actual generic fibre when the
chosen birational isomorphism is on the whole preimage of the target
open. This computes the schematic pullback, not only its image. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R]

theorem nativeSameFGenericFromDenseOpenIso_isPullback (f : X ⟶ Spec R)
    (W : (Spec R).Opens) (hW : Dense W.1)
    (e : ((f ⁻¹ᵁ W : X.Opens) : Scheme) ≅ (W : Scheme))
    (same : (f ⁻¹ᵁ W).ι ≫ f = e.hom ≫ W.ι) :
    IsPullback (nativeSameFGenericFromDenseOpenIso e hW)
      (𝟙 (Spec (NativeSameFFractionRing R))) f (Spec.map (nativeSameFFractionMap R)) := by
  let K := Spec (NativeSameFFractionRing R)
  let g : K ⟶ Spec R := Spec.map (nativeSameFFractionMap R)
  let U : X.Opens := f ⁻¹ᵁ W
  let l : K ⟶ (W : Scheme) :=
    nativeSameFFractionLiftToOpen W (nativeSameFBirationalTargetOpen_nonempty W hW)
  have hl : l ≫ W.ι = g :=
    nativeSameFFractionLiftToOpen_over W (nativeSameFBirationalTargetOpen_nonempty W hW)
  have readRestrict : f ∣_ W = e.hom := by
    apply (cancel_mono W.ι).mp
    exact (morphismRestrict_ι f W).trans same
  have right : IsPullback U.ι e.hom f W.ι := by
    rw [← readRestrict]
    exact (isPullback_morphismRestrict f W).flip
  have left : IsPullback (l ≫ e.inv) (𝟙 K) e.hom l :=
    IsPullback.of_vert_isIso ⟨by
      simp only [Category.assoc, e.inv_hom_id, Category.comp_id, Category.id_comp]⟩
  have outer : IsPullback ((l ≫ e.inv) ≫ U.ι) (𝟙 K) f (l ≫ W.ι) :=
    left.paste_horiz right
  rw [hl] at outer
  change IsPullback (l ≫ e.inv ≫ U.ι) (𝟙 K) f g
  simpa only [Category.assoc] using outer

#print axioms nativeSameFGenericFromDenseOpenIso_isPullback
end HigherReconstruction.D5ActualAffine
end
