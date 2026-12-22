import D5ActualAtlasChartPrincipalBasis
import D5ActualSectionEndExistsLocalizedOpen
import D5ActualSectionEndNestedLocalizationNaturality

/-! Start from one End of sections on the original affine chart in X.
Its unique extensions to the genuine principal images act on the same
sheaf T on X and already commute with smaller principal restrictions. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualChartBasicOpen_mul (j : Spec A ⟶ X) [IsOpenImmersion j] (a b : A) :
    nativeActualChartBasicOpen j (a*b) = nativeActualChartBasicOpen j a ⊓ nativeActualChartBasicOpen j b := by
  let U := nativeActualChartBasicOpen j (a*b)
  let V := nativeActualChartBasicOpen j a ⊓ nativeActualChartBasicOpen j b
  have hu : U ≤ j.opensRange := nativeActualChartBasicOpen_le j (a*b)
  have hv : V ≤ j.opensRange := inf_le_left.trans (nativeActualChartBasicOpen_le j a)
  have same : j ⁻¹ᵁ U = j ⁻¹ᵁ V := by
    change j ⁻¹ᵁ (nativeActualChartBasicOpen j (a*b)) =
      j ⁻¹ᵁ (nativeActualChartBasicOpen j a) ⊓ j ⁻¹ᵁ (nativeActualChartBasicOpen j b)
    rw [nativeActualChartBasicOpen_preimage, nativeActualChartBasicOpen_preimage,
      nativeActualChartBasicOpen_preimage, PrimeSpectrum.basicOpen_mul]
  have hu' : j ''ᵁ (j ⁻¹ᵁ U) = U := by
    rw [j.image_preimage_eq_opensRange_inter, inf_eq_right.mpr hu]
  have hv' : j ''ᵁ (j ⁻¹ᵁ V) = V := by
    rw [j.image_preimage_eq_opensRange_inter, inf_eq_right.mpr hv]
  exact hu'.symm.trans ((congrArg (fun W : (Spec A).Opens => j ''ᵁ W) same).trans hv')

structure NativeOriginalChartBasicEndFamily (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules) where
  on : ∀ a : A, Module.End (chartRing (nativeActualChartBasicOpen j a))
    (chartSections (nativeActualChartBasicOpen j a) T)
  natural : ∀ (a b : A) (h : nativeActualChartBasicOpen j b ≤ nativeActualChartBasicOpen j a)
    (x : chartSections (nativeActualChartBasicOpen j a) T),
    nativeActualSectionsRestriction (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen j b) h T (on a x) =
      on b (nativeActualSectionsRestriction (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen j b) h T x)

structure NativeOriginalChartSectionLocalizations (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules) where
  S : A → Submonoid (X.presheaf.obj (op j.opensRange))
  ringLoc : ∀ a : A,
    let h := nativeActualChartBasicOpen_le j a
    letI : Algebra (X.presheaf.obj (op j.opensRange)) (X.presheaf.obj (op (nativeActualChartBasicOpen j a))) :=
      (X.presheaf.map (homOfLE h).op).hom.toAlgebra
    IsLocalization (S a) (X.presheaf.obj (op (nativeActualChartBasicOpen j a)))
  modLoc : ∀ a : A,
    let V := nativeActualChartBasicOpen j a
    let h := nativeActualChartBasicOpen_le j a
    letI : Module (X.presheaf.obj (op j.opensRange)) (chartSections V T) :=
      nativeActualSectionModule j.opensRange V h T
    IsLocalizedModule (S a)
      (show chartSections j.opensRange T →ₗ[X.presheaf.obj (op j.opensRange)] chartSections V T from
        nativeActualSectionsRestriction j.opensRange V h T)

namespace NativeOriginalChartSectionLocalizations
variable {j : Spec A ⟶ X} [IsOpenImmersion j] {T : X.Modules}
variable (L : NativeOriginalChartSectionLocalizations j T)
variable (f : Module.End (chartRing j.opensRange) (chartSections j.opensRange T))

include L in
theorem principalExtension (a : A) :
    ∃! g : Module.End (chartRing (nativeActualChartBasicOpen j a)) (chartSections (nativeActualChartBasicOpen j a) T),
      ∀ x : chartSections j.opensRange T,
        g (nativeActualSectionsRestriction j.opensRange (nativeActualChartBasicOpen j a)
          (nativeActualChartBasicOpen_le j a) T x) =
        nativeActualSectionsRestriction j.opensRange (nativeActualChartBasicOpen j a)
          (nativeActualChartBasicOpen_le j a) T (f x) :=
  nativeActualSectionEnd_existsUnique_on_localizedOpen
    j.opensRange (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a) T
    (L.S a) (L.ringLoc a) (L.modLoc a) f

def basicEndFamily : NativeOriginalChartBasicEndFamily j T where
  on a := (L.principalExtension f a).exists.choose
  natural a b h y :=
    nativeActualSectionEnd_nestedLocalization_natural j.opensRange
      (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen j b)
      (nativeActualChartBasicOpen_le j a) h T (L.S a) (L.ringLoc a) (L.modLoc a)
      f ((L.principalExtension f a).exists.choose) ((L.principalExtension f b).exists.choose)
      ((L.principalExtension f a).exists.choose_spec) ((L.principalExtension f b).exists.choose_spec) y

theorem basicEndFamily_reads_original (a : A) (x : chartSections j.opensRange T) :
    (L.basicEndFamily f).on a (nativeActualSectionsRestriction j.opensRange (nativeActualChartBasicOpen j a)
      (nativeActualChartBasicOpen_le j a) T x) =
      nativeActualSectionsRestriction j.opensRange (nativeActualChartBasicOpen j a)
        (nativeActualChartBasicOpen_le j a) T (f x) :=
  (L.principalExtension f a).exists.choose_spec x

#print axioms nativeActualChartBasicOpen_mul
#print axioms principalExtension
#print axioms basicEndFamily
#print axioms basicEndFamily_reads_original
end NativeOriginalChartSectionLocalizations
end HigherReconstruction.D5ActualAffine
end
