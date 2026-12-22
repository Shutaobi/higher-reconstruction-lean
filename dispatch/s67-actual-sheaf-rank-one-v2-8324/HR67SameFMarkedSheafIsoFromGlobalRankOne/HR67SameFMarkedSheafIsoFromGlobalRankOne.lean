import HigherReconstruction.HR67SameFMarkedOffDiagonalIsoLifts
import HigherReconstruction.HR67SameFMarkedCornerReinsertComp
import HigherReconstruction.HR67SameFMarkedCornerReinsertAlgebra

/-! Compare the two compositions of the opposite lifted arrows on the
same original sheaf summands. This is a conditional rank-one
reflection statement for the actual marked natural End map. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine

open AlgebraicGeometry CategoryTheory

universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}
variable (f : X ⟶ Spec R) (topIso : IsIso f.appTop)
variable {T : X.Modules} (j : nativeStructureModule X ⟶ T)
  (p : T ⟶ nativeStructureModule X) (split : j ≫ p = 𝟙 _)
variable (S : NativeActualMarkedModuleSummand T (1 - End.of (p ≫ j)))

theorem nativeSameFMarkedSheafIso_ofGlobalRankOne :
    let a := nativeActualContractionGammaHom f
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Module R (NativeActualGlobalSections S.summand) :=
      nativeActualGlobalSectionBaseModule a S.summand
    Function.Bijective (nativeSameFMarkedGlobalEndPush f topIso j p split S) →
      (R ≃ₗ[R] NativeActualGlobalSections S.summand) →
      Nonempty (nativeStructureModule X ≅ S.summand) := by
  let a := nativeActualContractionGammaHom f
  letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
  let M := NativeActualGlobalSections S.summand
  letI : Module R M := nativeActualGlobalSectionBaseModule a S.summand
  let τ := nativeSameFMarkedGlobalEndPush f topIso j p split S
  let e₀ := nativeSameFMarkedCornerVertex j p none
  let e₁ := nativeSameFMarkedCornerVertex j p (some ())
  let A := nativeSameFMarkedCornerSummand j p split S none
  change Function.Bijective τ → (R ≃ₗ[R] M) → Nonempty (nativeStructureModule X ≅ S.summand)
  intro hτ k
  obtain ⟨⟨g, hg, _⟩, ⟨h, hh, _⟩⟩ := nativeSameFMarkedOffDiagonalIsoLifts f topIso j p split S hτ k
  let U : Module.End R (R × M) := (LinearMap.inr R R M).comp (k.toLinearMap.comp (LinearMap.fst R R M))
  let V : Module.End R (R × M) := (LinearMap.inl R R M).comp (k.symm.toLinearMap.comp (LinearMap.snd R R M))
  have hU : τ (A.cornerReinsert S g) = U := hg
  have hV : τ (S.cornerReinsert A h) = V := hh
  have hVU : V * U = τ e₀ := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change (k.symm (k r), (0 : M)) = τ e₀ (r, m)
    have hpair : (k.symm (k r), (0 : M)) = (r, 0) :=
      Prod.ext (k.symm_apply_apply r) rfl
    have hread : τ e₀ (r, m) = (r, (0 : M)) :=
      nativeSameFMarkedGlobalEndPush_free f topIso j p split S r m
    exact hpair.trans hread.symm
  have hUV : U * V = τ e₁ := by
    apply LinearMap.ext
    rintro ⟨r, m⟩
    change ((0 : R), k (k.symm m)) = τ e₁ (r, m)
    have hpair : ((0 : R), k (k.symm m)) = (0, m) :=
      Prod.ext rfl (k.apply_symm_apply m)
    have hread : τ e₁ (r, m) = ((0 : R), m) :=
      nativeSameFMarkedGlobalEndPush_complement f topIso j p split S r m
    exact hpair.trans hread.symm
  have h₀ : τ (A.cornerReinsert A (g ≫ h)) = τ e₀ := calc
    _ = τ (S.cornerReinsert A h * A.cornerReinsert S g) :=
      congrArg τ (A.cornerReinsert_comp S A g h)
    _ = τ (S.cornerReinsert A h) * τ (A.cornerReinsert S g) := map_mul τ _ _
    _ = V * U := congrArg₂ (fun x y : Module.End R (R × M) => x * y) hV hU
    _ = _ := hVU
  have h₁ : τ (S.cornerReinsert S (h ≫ g)) = τ e₁ := calc
    _ = τ (A.cornerReinsert S g * S.cornerReinsert A h) :=
      congrArg τ (S.cornerReinsert_comp A S h g)
    _ = τ (A.cornerReinsert S g) * τ (S.cornerReinsert A h) := map_mul τ _ _
    _ = U * V := congrArg₂ (fun x y : Module.End R (R × M) => x * y) hU hV
    _ = _ := hUV
  have hg₀ : A.cornerReinsert A (g ≫ h) = A.cornerReinsert A (1 : End A.summand) :=
    hτ.1 (h₀.trans (congrArg τ A.cornerReinsert_self_one).symm)
  have hg₁ : S.cornerReinsert S (h ≫ g) = S.cornerReinsert S (1 : End S.summand) :=
    hτ.1 (h₁.trans (congrArg τ S.cornerReinsert_self_one).symm)
  have gh : g ≫ h = 𝟙 (nativeStructureModule X) := calc
    _ = A.cornerExtract A (A.cornerReinsert A (g ≫ h)) := (A.cornerExtract_reinsert A _).symm
    _ = A.cornerExtract A (A.cornerReinsert A (1 : End A.summand)) := congrArg (A.cornerExtract A) hg₀
    _ = _ := A.cornerExtract_reinsert A _
  have hg' : h ≫ g = 𝟙 S.summand := calc
    _ = S.cornerExtract S (S.cornerReinsert S (h ≫ g)) := (S.cornerExtract_reinsert S _).symm
    _ = S.cornerExtract S (S.cornerReinsert S (1 : End S.summand)) := congrArg (S.cornerExtract S) hg₁
    _ = _ := S.cornerExtract_reinsert S _
  exact ⟨{ hom := g, inv := h, hom_inv_id := gh, inv_hom_id := hg' }⟩

#print axioms nativeSameFMarkedSheafIso_ofGlobalRankOne
end HigherReconstruction.D5ActualAffine
end
