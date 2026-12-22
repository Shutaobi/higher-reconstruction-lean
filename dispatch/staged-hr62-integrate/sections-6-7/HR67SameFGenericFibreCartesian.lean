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
  let eta : K ⟶ X := nativeSameFGenericFromDenseOpenIso e hW
  have w : eta ≫ f = 𝟙 K ≫ g := by
    rw [Category.id_comp]
    exact nativeSameFGenericFromDenseOpenIso_over f e hW same

  let p₁ : pullback f g ⟶ X := pullback.fst f g
  let p₂ : pullback f g ⟶ K := pullback.snd f g
  have p_read : p₁ ≫ f = p₂ ≫ g := pullback.condition
  have lands : Set.range p₁.base ⊆ U.1 := by
    rintro _ ⟨z, rfl⟩
    have hb : f.base (p₁.base z) = g.base (p₂.base z) := by
      simpa only [Scheme.comp_base_apply] using
        congrArg (fun m : pullback f g ⟶ Spec R => m.base z) p_read
    change f.base (p₁.base z) ∈ W.1
    rw [hb]
    exact nativeSameFFractionRange_in_open W (nativeSameFBirationalTargetOpen_nonempty W hW)
      ⟨p₂.base z, rfl⟩
  have landRange : Set.range p₁.base ⊆ Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact lands
  let b : pullback f g ⟶ (U : Scheme) := IsOpenImmersion.lift U.ι p₁ landRange
  have b_read : b ≫ U.ι = p₁ := IsOpenImmersion.lift_fac _ _ _
  have b_to_W : b ≫ e.hom = p₂ ≫ l := by
    apply (cancel_mono W.ι).mp
    calc
      _ = b ≫ (e.hom ≫ W.ι) := Category.assoc _ _ _
      _ = b ≫ (U.ι ≫ f) :=
        congrArg (fun m : (U : Scheme) ⟶ Spec R => b ≫ m) same.symm
      _ = p₁ ≫ f := by rw [← Category.assoc, b_read]
      _ = p₂ ≫ g := p_read
      _ = p₂ ≫ (l ≫ W.ι) := congrArg (fun m : K ⟶ Spec R => p₂ ≫ m) hl.symm
      _ = _ := (Category.assoc _ _ _).symm
  have p₂_eta : p₂ ≫ eta = p₁ := by
    change p₂ ≫ (l ≫ e.inv ≫ U.ι) = p₁
    calc
      _ = ((p₂ ≫ l) ≫ e.inv) ≫ U.ι := by simp only [Category.assoc]
      _ = ((b ≫ e.hom) ≫ e.inv) ≫ U.ι := by rw [b_to_W]
      _ = b ≫ U.ι := by simp only [Category.assoc, e.hom_inv_id, Category.id_comp]
      _ = p₁ := b_read

  let t : K ⟶ pullback f g := pullback.lift eta (𝟙 K) w
  have t₁ : t ≫ p₁ = eta := pullback.lift_fst _ _ _
  have t₂ : t ≫ p₂ = 𝟙 K := pullback.lift_snd _ _ _
  let eF : K ≅ pullback f g :=
    { hom := t
      inv := p₂
      hom_inv_id := t₂
      inv_hom_id := by
        apply pullback.hom_ext
        · change (p₂ ≫ t) ≫ p₁ = 𝟙 (pullback f g) ≫ p₁
          rw [Category.assoc, t₁, p₂_eta, Category.id_comp]
        · change (p₂ ≫ t) ≫ p₂ = 𝟙 (pullback f g) ≫ p₂
          rw [Category.assoc, t₂, Category.comp_id, Category.id_comp] }
  exact IsPullback.of_iso_pullback ⟨w⟩ eF t₁ t₂

#print axioms nativeSameFGenericFromDenseOpenIso_isPullback
end HigherReconstruction.D5ActualAffine
end
