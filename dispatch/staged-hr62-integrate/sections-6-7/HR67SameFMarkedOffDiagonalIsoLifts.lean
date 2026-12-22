import HigherReconstruction.HR67SameFMarkedComplementVertexRead
import HR67SameFMarkedGlobalEndLiftCorner

/-! If the actual Gamma(S) is identified with R, the two opposite
linear blocks lift uniquely on the original free and complementary
sheaves. The same marked evaluation and both endpoints are retained. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedOffDiagonalIsoLifts :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    let M := NativeActualGlobalSections S.summand
    let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
    let A := nativeSameFMarkedCornerSummand j p split S none
    ∀ (_ : Function.Bijective τ) (k : R ≃ₗ[R] M),
      (∃! g : nativeStructureModule X ⟶ S.summand,
        τ (A.cornerReinsert S g) =
          (LinearMap.inr R R M).comp (k.toLinearMap.comp (LinearMap.fst R R M))) ∧
      (∃! h : S.summand ⟶ nativeStructureModule X,
        τ (S.cornerReinsert A h) =
          (LinearMap.inl R R M).comp (k.symm.toLinearMap.comp (LinearMap.snd R R M))) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeActualGlobalSections S.summand
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let A := nativeSameFMarkedCornerSummand j p split S none
  let e₀ := nativeSameFMarkedCornerVertex j p none
  let e₁ := nativeSameFMarkedCornerVertex j p (some ())
  change ∀ (_ : Function.Bijective τ) (k : R ≃ₗ[R] M),
    (∃! g : nativeStructureModule X ⟶ S.summand,
      τ (A.cornerReinsert S g) =
        (LinearMap.inr R R M).comp (k.toLinearMap.comp (LinearMap.fst R R M))) ∧
    (∃! h : S.summand ⟶ nativeStructureModule X,
      τ (S.cornerReinsert A h) =
        (LinearMap.inl R R M).comp (k.symm.toLinearMap.comp (LinearMap.snd R R M)))
  intro hτ k
  let U : Module.End R (R × M) := (LinearMap.inr R R M).comp (k.toLinearMap.comp (LinearMap.fst R R M))
  let V : Module.End R (R × M) := (LinearMap.inl R R M).comp (k.symm.toLinearMap.comp (LinearMap.snd R R M))
  have h₀ (r : R) (m : M) : τ e₀ (r, m) = (r, 0) :=
    nativeSameFMarkedGlobalEndPush_free f topIso j p split S r m
  have h₁ (r : R) (m : M) : τ e₁ (r, m) = (0, m) :=
    nativeSameFMarkedGlobalEndPush_complement f topIso j p split S r m
  have hU : τ e₁ * U * τ e₀ = U := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change τ e₁ (U (τ e₀ (r, m))) = U (r, m)
    rw [h₀ r m]
    change τ e₁ (0, k r) = (0, k r)
    exact h₁ 0 (k r)
  have hV : τ e₀ * V * τ e₁ = V := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change τ e₀ (V (τ e₁ (r, m))) = V (r, m)
    rw [h₁ r m]
    change τ e₀ (k.symm m, 0) = (k.symm m, 0)
    exact h₀ (k.symm m) 0
  exact ⟨nativeSameFMarkedGlobalEndLiftCorner f topIso j p split S none (some ()) hτ U hU,
    nativeSameFMarkedGlobalEndLiftCorner f topIso j p split S (some ()) none hτ V hV⟩

#print axioms nativeSameFMarkedOffDiagonalIsoLifts
end HigherReconstruction.D5ActualAffine
end
