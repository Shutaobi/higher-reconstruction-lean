import HROriginalKMOffOpenIdentityGlue

/-! Move identity-valued restrictions through the exact native
Cartesian squares. The relative map to the arc is the unique
universal lift on the same original contraction. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffIdentityPasting
universe u
variable {T A X Y B : Scheme.{u}}

theorem identityPullback_postcomp_iso {s : T ⟶ X} {f : X ⟶ B} {q : T ⟶ B}
    (h : IsPullback s (𝟙 T) f q) (e : B ≅ Y) :
    IsPullback s (𝟙 T) (f ≫ e.hom) (q ≫ e.hom) := by
  refine h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

theorem identityPullback_paste_vert {s : T ⟶ X} {r : T ⟶ Y}
    {g : Y ⟶ X} {f : X ⟶ B} {q : T ⟶ B}
    (h₁ : IsPullback s (𝟙 T) f q) (h₂ : IsPullback r (𝟙 T) g s) :
    IsPullback r (𝟙 T) (g ≫ f) q := by
  simpa only [Category.id_comp] using h₂.paste_vert h₁

variable {a : Y ⟶ X} {b : Y ⟶ A} {f : X ⟶ B} {q : A ⟶ B}
variable (h : IsPullback a b f q) {s : T ⟶ X} {j : T ⟶ A}
variable (hT : IsPullback s (𝟙 T) f (j ≫ q))

def identityPullback_lift_through : T ⟶ Y :=
  h.lift s j (by simpa only [Category.id_comp] using hT.w)

theorem identityPullback_lift_through_old :
    identityPullback_lift_through h hT ≫ a = s :=
  h.lift_fst _ _ _

theorem identityPullback_lift_through_new :
    identityPullback_lift_through h hT ≫ b = j :=
  h.lift_snd _ _ _

theorem identityPullback_lift_through_isPullback :
    IsPullback (identityPullback_lift_through h hT) (𝟙 T) b j := by
  have hw : identityPullback_lift_through h hT ≫ b = (𝟙 T) ≫ j := by
    rw [identityPullback_lift_through_new, Category.id_comp]
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  refine PullbackCone.IsLimit.mk hw (fun D => D.snd) ?_ ?_ ?_
  · intro D
    have he : (D.fst ≫ a) ≫ f = D.snd ≫ (j ≫ q) := by
      rw [Category.assoc, h.w, ← Category.assoc, D.condition, Category.assoc]
    let z := hT.lift (D.fst ≫ a) D.snd he
    have hz : z = D.snd := by
      simpa only [Category.comp_id] using hT.lift_snd (D.fst ≫ a) D.snd he
    apply h.hom_ext
    · rw [Category.assoc, identityPullback_lift_through_old]
      change D.snd ≫ s = D.fst ≫ a
      rw [← hz]
      exact hT.lift_fst _ _ _
    · rw [Category.assoc, identityPullback_lift_through_new]
      change D.snd ≫ j = D.fst ≫ b
      exact D.condition.symm
  · intro D
    exact Category.comp_id _
  · intro D m _ hm
    exact (Category.comp_id m).symm.trans hm

#print axioms identityPullback_postcomp_iso
#print axioms identityPullback_paste_vert
#print axioms identityPullback_lift_through_old
#print axioms identityPullback_lift_through_new
#print axioms identityPullback_lift_through_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffIdentityPasting
