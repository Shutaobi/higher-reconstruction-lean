import HigherReconstruction.HR67SameFMarkedComplementVertexRead
import HR67SameFMarkedGlobalEndLiftCorner

/-! Exact lift of an arbitrary endomorphism of the actual Gamma(S)
block back to the same S. The only bijectivity hypothesis is on the
fixed natural comparison, not on an abstract End isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedComplementEndLift :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let M := NativeActualGlobalSections S.summand
    let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
    ∀ (_ : Function.Bijective τ) (v : Module.End R M),
      ∃! g : S.summand ⟶ S.summand,
        τ (S.cornerReinsert S g) = (LinearMap.inr R R M).comp (v.comp (LinearMap.snd R R M)) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeActualGlobalSections S.summand
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let e₁ := nativeSameFMarkedCornerVertex j p (some ())
  change ∀ (_ : Function.Bijective τ) (v : Module.End R M),
    ∃! g : S.summand ⟶ S.summand,
      τ (S.cornerReinsert S g) = (LinearMap.inr R R M).comp (v.comp (LinearMap.snd R R M))
  intro h v
  let b : Module.End R (R × M) := (LinearMap.inr R R M).comp (v.comp (LinearMap.snd R R M))
  have he (r : R) (m : M) : τ e₁ (r, m) = (0, m) :=
    nativeSameFMarkedGlobalEndPush_complement f topIso j p split S r m
  have hb : τ e₁ * b * τ e₁ = b := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change τ e₁ (b (τ e₁ (r, m))) = b (r, m)
    rw [he r m]
    change τ e₁ (0, v m) = (0, v m)
    exact he 0 (v m)
  exact nativeSameFMarkedGlobalEndLiftCorner f topIso j p split S (some ()) (some ()) h b hb

#print axioms nativeSameFMarkedComplementEndLift
end HigherReconstruction.D5ActualAffine
end
