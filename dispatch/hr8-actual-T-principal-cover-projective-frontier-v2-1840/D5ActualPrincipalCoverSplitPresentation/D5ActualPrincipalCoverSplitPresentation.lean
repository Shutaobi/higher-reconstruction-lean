import D5ActualLocalizedSplittingPower
import D5ActualPrincipalCoverDetectSubmodule

/-! One integral q which genuinely splits on every principal piece
splits globally once its target is finitely presented. This uses
membership of the identity in the range of postcomposition by q. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actual_split_of_principal_localizedCover
    {R F M I : Type*} [CommRing R]
    [AddCommGroup F] [Module R F] [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]
    (F' N : I → Type*) [∀ i, AddCommGroup (F' i)] [∀ i, Module R (F' i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (a : I → R) (cover : Ideal.span (Set.range a) = ⊤)
    (lF : ∀ i, F →ₗ[R] F' i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lF i)]
    (lM : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lM i)]
    (q : F →ₗ[R] M)
    (localSplit : ∀ i, ∃ z : N i →ₗ[R] F' i,
      (IsLocalizedModule.map (Submonoid.powers (a i)) (lF i) (lM i) q).comp z = LinearMap.id) :
    ∃ g : M →ₗ[R] F, q.comp g = LinearMap.id := by
  let post : (M →ₗ[R] F) →ₗ[R] (M →ₗ[R] M) := LinearMap.llcomp R M F M q
  have h : (LinearMap.id : M →ₗ[R] M) ∈ LinearMap.range post := by
    apply actual_mem_submodule_of_cover_powers a cover
    intro i
    obtain ⟨z,hz⟩ := localSplit i
    obtain ⟨t,v,hv⟩ := actual_localized_splitting_scaled
      (Submonoid.powers (a i)) (lF i) (lM i) q z hz
    exact ⟨t, v, hv⟩
  exact h

#print axioms actual_split_of_principal_localizedCover
end HigherReconstruction.D5ActualAffine
end
