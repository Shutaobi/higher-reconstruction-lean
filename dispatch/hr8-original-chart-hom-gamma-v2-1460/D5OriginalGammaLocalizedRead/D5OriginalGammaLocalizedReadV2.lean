import HigherReconstruction.D5GeoCompletedChartSectionHom
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.RingTheory.Localization.Basic

/-! An exact gluing row gives localization of the original endomorphism
restriction, once the two localization comparisons on the actual chart
and overlap coefficients are supplied. This does not supply the comparisons
or replace the source endomorphism ring by a single chart's endomorphisms. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open CategoryTheory Generation
universe u v w

section Equalizer
variable {R A A' Y Y' E E' : Type u}
  [CommRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup Y] [Module R Y] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']
  (S : Submonoid R)
  (i : A →ₗ[R] Y) (i' : A' →ₗ[R] Y') (d : Y →ₗ[R] E) (d' : Y' →ₗ[R] E')
  (g : A →ₗ[R] A')
  (l₀ : Y →ₗ[R] Y') (l₁ : E →ₗ[R] E')
  [IsLocalizedModule S l₀] [IsLocalizedModule S l₁]

theorem localized_of_exactRead {D : Type u}
    [CommRing D] [Algebra R D] [IsLocalization S D] [Module D A'] [IsScalarTower R D A']
    (hi : Function.Injective i) (hi' : Function.Injective i')
    (exact₀ : Function.Exact i d) (closed₁ : ∀ x, d' (i' x) = 0)
    (comm₀ : ∀ x, i' (g x) = l₀ (i x)) (comm₁ : ∀ y, d' (l₀ y) = l₁ (d y)) :
    IsLocalizedModule S g where
  map_units s := by
    apply (Module.End.isUnit_iff _).mpr
    change Function.Bijective (fun x : A' => (s:R) • x)
    simp_rw [← IsScalarTower.algebraMap_smul D (s:R)]
    exact (IsLocalization.map_units D s).smul_bijective
  surj := by
    intro a'
    obtain ⟨⟨y,s⟩,hy⟩ := IsLocalizedModule.surj S l₀ (i' a')
    change (s:R) • i' a' = l₀ y at hy
    have hzero : l₁ (d y) = l₁ 0 := by
      rw [← comm₁ y,← hy,map_smul,closed₁ a',smul_zero,map_zero]
    obtain ⟨t,ht⟩ := (IsLocalizedModule.eq_iff_exists S l₁).mp hzero
    have hdy : d ((t:R) • y) = 0 :=
      (map_smul d _ _).trans (ht.trans (smul_zero _))
    obtain ⟨a,ha⟩ := (exact₀ ((t:R) • y)).mp hdy
    refine ⟨⟨a,t*s⟩,hi' ?_⟩
    calc
      i' (((t*s:S):R) • a') = (t:R) • ((s:R) • i' a') := by
        rw [map_smul,Submonoid.coe_mul,mul_smul]
      _ = (t:R) • l₀ y := congrArg (fun x : Y' => (t:R) • x) hy
      _ = l₀ ((t:R) • y) := (map_smul l₀ _ _).symm
      _ = i' (g a) := ((comm₀ a).trans (congrArg l₀ ha)).symm
  exists_of_eq := by
    intro a b hab
    have hl : l₀ (i a) = l₀ (i b) :=
      (comm₀ a).symm.trans ((congrArg i' hab).trans (comm₀ b))
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists S l₀).mp hl
    exact ⟨s,hi ((map_smul i _ _).trans (hs.trans (map_smul i _ _).symm))⟩
end Equalizer

section ActualRead
variable {R Y Y' : Type u} [CommRing R]
  (S : Submonoid R)
  [Ring Y] [Algebra R Y] [Ring Y'] [Algebra R Y']
  {N N' : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
  [∀ n, AddCommGroup (N' n)] [∀ n, Module R (N' n)]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C]
  {C' : Type w} [Category.{u} C'] [Preadditive C'] [Linear R C']
  {T : ℤ → C ⥤ C} {X : C} {T' : ℤ → C' ⥤ C'} {X' : C'}
  {d₀ : Y →ₗ[R] N 0} {d₁ : ∀ n, N n →ₗ[R] N (n+1)}
  {d₀' : Y' →ₗ[R] N' 0} {d₁' : ∀ n, N' n →ₗ[R] N' (n+1)}
  (p : LocalRead T X d₀ d₁) (q : LocalRead T' X' d₀' d₁')
  (restrictEnd : End X →ₐ[R] End X')
  (l₀ : Y →ₗ[R] Y') (l₁ : N 0 →ₗ[R] N' 0)
  [IsLocalizedModule S l₀] [IsLocalizedModule S l₁]

/-- The map localized is the given restriction of the original categorical
endomorphism, and the commutation law explicitly identifies its coefficient
on the same charts. -/
theorem actualGamma_localization_interface {D : Type u}
    [CommRing D] [Algebra R D] [IsLocalization S D]
    [Module D (End X')] [IsScalarTower R D (End X')]
    (readback : ∀ a, q.entry (restrictEnd a) = l₀ (p.entry a))
    (faces : ∀ y, d₀' (l₀ y) = l₁ (d₀ y)) :
    IsLocalizedModule S restrictEnd.toLinearMap :=
  localized_of_exactRead (D:=D) S p.entry.toLinearMap q.entry.toLinearMap d₀ d₀'
    restrictEnd.toLinearMap l₀ l₁ p.separated q.separated
    (fun y => p.glue y) (fun a => (q.glue _).mpr ⟨a,rfl⟩) readback faces
end ActualRead

#print axioms localized_of_exactRead
#print axioms actualGamma_localization_interface
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
