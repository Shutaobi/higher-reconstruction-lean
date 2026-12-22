import D5ActualPrincipalCoverDetectSubmodule
import Mathlib.RingTheory.Finiteness.Basic

/-! Lift each actual finite set of principal-chart generators by clearing
its chosen denominators. The lifted finite set spans the original module
because the original principal denominators generate the unit ideal.
No finite presentation or projectivity is assumed or concluded. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualModuleFinite_of_principal_localizedCover
    {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype I]
    (D N : I → Type*) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module (D i) (N i)]
    [∀ i, IsScalarTower R (D i) (N i)]
    (a : I → R) (cover : Ideal.span (Set.range a) = ⊤)
    [∀ i, IsLocalization (Submonoid.powers (a i)) (D i)]
    (f : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (f i)]
    (localFinite : ∀ i, Module.Finite (D i) (N i)) : Module.Finite R M := by
  classical
  have loc : ∀ i, ∃ s : Finset (N i), Submodule.span (D i) (s : Set (N i)) = ⊤ :=
    fun i => (localFinite i).1
  choose G hG using loc
  have lifted : ∀ (i : I) (k : {x // x ∈ G i}),
      ∃ (y : M) (s : Submonoid.powers (a i)), s • (k.val : N i) = f i y := by
    intro i k
    obtain ⟨⟨y,s⟩,h⟩ := IsLocalizedModule.surj (S := Submonoid.powers (a i)) (f i) (k.val : N i)
    exact ⟨y,s,h⟩
  choose y d read using lifted
  let F := Σ i, {x // x ∈ G i}
  let family (k : F) : M := y k.fst k.snd
  let L := Submodule.span R (Set.range family)
  have locTop (i : I) : L.localized' (D i) (Submonoid.powers (a i)) (f i) = ⊤ := by
    apply top_unique
    rw [← hG i]
    refine Submodule.span_le.mpr ?_
    intro v hv
    let j : {x // x ∈ G i} := ⟨v,hv⟩
    have mem : y i j ∈ L := Submodule.subset_span (Set.mem_range_self (⟨i,j⟩ : F))
    exact (Submodule.mem_localized' (D i) (Submonoid.powers (a i)) (f i) L v).mpr
      ⟨y i j, mem, d i j, IsLocalizedModule.mk'_eq_iff.mpr (read i j).symm⟩
  have full : L = ⊤ := by
    apply top_unique
    intro x _
    apply actual_mem_submodule_of_cover_powers a cover L x
    intro i
    apply actual_mem_submodule_after_clearing (D := D i) (Submonoid.powers (a i)) (f i) L x
    rw [locTop i]
    exact Submodule.mem_top
  refine ⟨?_⟩
  rw [← full]
  exact Submodule.fg_span (Set.finite_range family)

#print axioms actualModuleFinite_of_principal_localizedCover
end HigherReconstruction.D5ActualAffine
end
