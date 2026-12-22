import D5ActualSectionsEndFaceComposition

/-! The actual End(T) faces commute over the one given original B
action. Each composite is compared to the *same* final chart restriction.
No affine incidence equation is substituted for sheaf-section equality. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {B : Type u} [CommRing B] {T : X.Modules}

theorem nativeActualEndBaseLinear_reads_composite
    (a : B →+* chartRing (⊤ : X.Opens))
    {U V W : X.Opens} (hVU : V ≤ U) (hWV : W ≤ V)
    {SU SW : Submonoid (chartRing U)} {SV : Submonoid (chartRing V)}
    (UV : NativeActualEndLocalization U V hVU T SU)
    (VW : NativeActualEndLocalization V W hWV T SV)
    (UW : NativeActualEndLocalization U W (hWV.trans hVU) T SW)
    (ring : NativeActualRingLocalizes U W (hWV.trans hVU) SW)
    (modu : NativeActualModuleLocalizes U W (hWV.trans hVU) T SW) :
    letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    (nativeActualEndLocalization_baseLinear a V W hWV T VW).comp
        (nativeActualEndLocalization_baseLinear a U V hVU T UV) =
      nativeActualEndLocalization_baseLinear a U W (hWV.trans hVU) T UW := by
  letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
  letI : Module B (NativeActualEndOnOpen T V) := nativeActualEndOnOpenBaseModule a V T
  letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
  apply LinearMap.ext
  intro f
  exact nativeActualEndLocalization_comp U V W hVU hWV T SU SW SV UV VW UW ring modu f

theorem nativeActualEndBaseLinear_actual_square
    (a : B →+* chartRing (⊤ : X.Opens))
    {U V₁ V₂ W : X.Opens} (h₁ : V₁ ≤ U) (h₂ : V₂ ≤ U) (k₁ : W ≤ V₁) (k₂ : W ≤ V₂)
    {S₁ S₂ SW : Submonoid (chartRing U)} {SV₁ : Submonoid (chartRing V₁)}
    {SV₂ : Submonoid (chartRing V₂)}
    (UV₁ : NativeActualEndLocalization U V₁ h₁ T S₁)
    (UV₂ : NativeActualEndLocalization U V₂ h₂ T S₂)
    (V₁W : NativeActualEndLocalization V₁ W k₁ T SV₁)
    (V₂W : NativeActualEndLocalization V₂ W k₂ T SV₂)
    (UW : NativeActualEndLocalization U W (k₁.trans h₁) T SW)
    (ring : NativeActualRingLocalizes U W (k₁.trans h₁) SW)
    (modu : NativeActualModuleLocalizes U W (k₁.trans h₁) T SW) :
    letI : Module B (NativeActualEndOnOpen T U) := nativeActualEndOnOpenBaseModule a U T
    letI : Module B (NativeActualEndOnOpen T V₁) := nativeActualEndOnOpenBaseModule a V₁ T
    letI : Module B (NativeActualEndOnOpen T V₂) := nativeActualEndOnOpenBaseModule a V₂ T
    letI : Module B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseModule a W T
    (nativeActualEndLocalization_baseLinear a V₁ W k₁ T V₁W).comp
        (nativeActualEndLocalization_baseLinear a U V₁ h₁ T UV₁) =
      (nativeActualEndLocalization_baseLinear a V₂ W k₂ T V₂W).comp
        (nativeActualEndLocalization_baseLinear a U V₂ h₂ T UV₂) :=
  (nativeActualEndBaseLinear_reads_composite a h₁ k₁ UV₁ V₁W UW ring modu).trans
    (nativeActualEndBaseLinear_reads_composite a h₂ k₂ UV₂ V₂W UW ring modu).symm

#print axioms nativeActualEndBaseLinear_reads_composite
#print axioms nativeActualEndBaseLinear_actual_square
end HigherReconstruction.D5ActualAffine
end
