import HigherReconstruction.HR67SameFMarkedComplementVertexRead

/-! A nonzero original sheaf summand has nontrivial actual global
sections if the already fixed End evaluation is injective. This
does not take nontriviality of an independently presented M as input. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedComplementGlobalNontrivial
    (hS : (𝟙 S.summand) ≠ (0 : S.summand ⟶ S.summand)) :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    Function.Injective (nativeSameFMarkedGlobalEndPush f topIso j p split S) →
      Nontrivial (NativeActualGlobalSections S.summand) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeActualGlobalSections S.summand
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let i := nativeSameFMarkedCornerVertex j p (some ())
  change Function.Injective τ → Nontrivial M
  intro hinj
  rcases subsingleton_or_nontrivial M with h | h
  · letI : Subsingleton M := h
    have hz : τ i = 0 := by
      apply LinearMap.ext
      rintro ⟨r, m⟩
      change τ i (r, m) = (0, 0)
      exact (nativeSameFMarkedGlobalEndPush_complement f topIso j p split S r m).trans
        (Prod.ext rfl (Subsingleton.elim _ _))
    have hi : i = 0 := hinj (hz.trans τ.map_zero.symm)
    have hs := S.incl_mark
    change S.incl ≫ i = S.incl at hs
    rw [hi, Limits.comp_zero] at hs
    exact (hS (by rw [← S.split, ← hs, Limits.zero_comp])).elim
  · exact h

#print axioms nativeSameFMarkedComplementGlobalNontrivial
end HigherReconstruction.D5ActualAffine
end
