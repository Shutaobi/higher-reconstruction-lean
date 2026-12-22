import HigherReconstruction.HR67SameFGenericFromOpenIso

/-! Affine tests for the same actual generic point. A nonzero element of
an integral affine chart cannot pull back to zero: its genuine
principal open is nonempty, and the point must land in its image.
The scheme map of the affine read is required to be the actual chart
factor; injectivity is proved, not supplied. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u

variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsDomain R]
variable {A : CommRingCat.{u}} [IsDomain A]
variable (η : Spec (NativeSameFFractionRing R) ⟶ X)
variable (meet : ∀ B : X.Opens, Set.Nonempty B.1 → Set.range η.base ⊆ B.1)
variable (j : Spec A ⟶ X) [IsOpenImmersion j]

def nativeSameFGenericLiftToAffineChart : Spec (NativeSameFFractionRing R) ⟶ Spec A :=
  IsOpenImmersion.lift j η (by
    let x : Spec A := ⟨⊥, Ideal.bot_prime⟩
    have nonempty : Set.Nonempty j.opensRange.1 := ⟨j.base x, x, rfl⟩
    exact meet j.opensRange nonempty)

omit [IsDomain R] in
theorem nativeSameFGenericLiftToAffineChart_over :
    nativeSameFGenericLiftToAffineChart η meet j ≫ j = η :=
  IsOpenImmersion.lift_fac _ _ _

include meet in
theorem nativeSameFGenericAffineRingRead_injective (a : A ⟶ NativeSameFFractionRing R)
    (sq : Spec.map a ≫ j = η) : Function.Injective a.hom := by
  intro x y he
  by_contra hn
  let d : A := x - y
  have hd : d ≠ 0 := sub_ne_zero.mpr hn
  let V : (Spec A).Opens := PrimeSpectrum.basicOpen d
  let B : X.Opens := ⟨j.base '' V.1, j.isOpenEmbedding.isOpenMap _ V.isOpen⟩
  let t : Spec A := ⟨⊥, Ideal.bot_prime⟩
  have ht : t ∈ V.1 := by
    apply (PrimeSpectrum.mem_basicOpen d t).mpr
    intro h
    exact hd (by simpa [t] using h)
  have hB : Set.Nonempty B.1 := ⟨j.base t, t, ht, rfl⟩
  let p : Spec (NativeSameFFractionRing R) := ⟨⊥, Ideal.bot_prime⟩
  have hp : η.base p ∈ B.1 := meet B hB ⟨p, rfl⟩
  change η.base p ∈ j.base '' V.1 at hp
  obtain ⟨v, hv, eh⟩ := hp
  have hc : j.base ((Spec.map a).base p) = η.base p := by
    rw [← Scheme.comp_base_apply]
    exact congrArg (fun k : Spec (NativeSameFFractionRing R) ⟶ X => k.base p) sq
  have hv₁ : v = (Spec.map a).base p := j.isOpenEmbedding.injective (eh.trans hc.symm)
  have hp₁ : (Spec.map a).base p ∈ V.1 := hv₁ ▸ hv
  have nh := (PrimeSpectrum.mem_basicOpen d ((Spec.map a).base p)).mp hp₁
  change a.hom d ∉ (⊥ : Ideal (NativeSameFFractionRing R)) at nh
  apply nh
  change a.hom (x - y) ∈ (⊥ : Ideal (NativeSameFFractionRing R))
  rw [map_sub, he, sub_self]
  exact Ideal.zero_mem _

theorem nativeSameFSpecMapAppTop_injective {B C : CommRingCat.{u}} (a : B ⟶ C)
    (ha : Function.Injective a.hom) : Function.Injective (Spec.map a).appTop.hom := by
  let eB : NativeSameFGlobalSectionRing (Spec B) ≃+* B :=
    (Scheme.ΓSpecIso B).commRingCatIsoToRingEquiv
  let eC : NativeSameFGlobalSectionRing (Spec C) ≃+* C :=
    (Scheme.ΓSpecIso C).commRingCatIsoToRingEquiv
  have read (b : B) : (Spec.map a).appTop.hom (eB.symm b) = eC.symm (a.hom b) :=
    congrArg (fun k : B ⟶ NativeSameFGlobalSectionRing (Spec C) => k.hom b)
      (Scheme.ΓSpecIso_inv_naturality a).symm
  intro x y h
  have hi : (Spec.map a).appTop.hom (eB.symm (eB x)) =
      (Spec.map a).appTop.hom (eB.symm (eB y)) := by
    simpa only [RingEquiv.symm_apply_apply] using h
  simp only [read] at hi
  exact eB.injective (ha (eC.symm.injective hi))

#print axioms nativeSameFGenericLiftToAffineChart_over
#print axioms nativeSameFGenericAffineRingRead_injective
#print axioms nativeSameFSpecMapAppTop_injective
end HigherReconstruction.D5ActualAffine
end
