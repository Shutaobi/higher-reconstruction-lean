import D5ActualPrincipalCoverFinitePresentation
import D5ActualPrincipalCoverSplitPresentation

/-! A single finite free integral presentation suffices for all pieces.
Use the actual localizations on its target and the tensor (hence
genuine localized) presentation source, then descend its kernel and
its splitting. No assumption that the integral target is free. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine

theorem actualFiniteProjective_of_principal_localizedCover
    {R M I : Type*} [CommRing R] [Fintype I] [AddCommGroup M] [Module R M]
    (D N : I → Type*) [∀ i, CommRing (D i)] [∀ i, Algebra R (D i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] [∀ i, Module (D i) (N i)]
    [∀ i, IsScalarTower R (D i) (N i)]
    (a : I → R) (cover : Ideal.span (Set.range a) = ⊤)
    [∀ i, IsLocalization (Submonoid.powers (a i)) (D i)]
    (lM : ∀ i, M →ₗ[R] N i) [∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lM i)]
    (finiteM : ∀ i, Module.Finite (D i) (N i))
    (projM : ∀ i, Module.Projective (D i) (N i)) :
    Module.Finite R M ∧ Module.Projective R M := by
  classical
  letI : Module.Finite R M := actualModuleFinite_of_principal_localizedCover D N a cover lM finiteM
  refine ⟨inferInstance, ?_⟩
  obtain ⟨n,q,hq⟩ := Module.Finite.exists_fin' R M
  let F := Fin n → R
  let F' (i : I) := TensorProduct R (D i) F
  let lF (i : I) : F →ₗ[R] F' i := TensorProduct.mk R (D i) F 1
  letI : ∀ i, IsLocalizedModule (Submonoid.powers (a i)) (lF i) :=
    fun i => (isLocalizedModule_iff_isBaseChange (Submonoid.powers (a i)) (D i) (lF i)).mpr
      (TensorProduct.isBaseChange R F (D i))
  have fFinite (i : I) : Module.Finite (D i) (F' i) := by
    dsimp [F', F]
    infer_instance
  have mFP (i : I) : Module.FinitePresentation (D i) (N i) := by
    letI := finiteM i
    letI := projM i
    exact Module.finitePresentation_of_projective (D i) (N i)
  letI : Module.FinitePresentation R M :=
    actualFinitePresentation_of_principal_localizedCover_presentation D F' N a cover lF lM q hq fFinite mFP
  have pieces (i : I) : ∃ z : N i →ₗ[R] F' i,
      (IsLocalizedModule.map (Submonoid.powers (a i)) (lF i) (lM i) q).comp z = LinearMap.id := by
    letI := projM i
    let S := Submonoid.powers (a i)
    let Q : F' i →ₗ[D i] N i := (IsLocalizedModule.map S (lF i) (lM i) q).extendScalarsOfIsLocalization S (D i)
    have hQ : Function.Surjective Q := IsLocalizedModule.map_surjective S (lF i) (lM i) q hq
    obtain ⟨z,hz⟩ := Module.projective_lifting_property Q (LinearMap.id : N i →ₗ[D i] N i) hQ
    exact ⟨z.restrictScalars R, LinearMap.ext fun y => DFunLike.congr_fun hz y⟩
  obtain ⟨v,hv⟩ := actual_split_of_principal_localizedCover F' N a cover lF lM q pieces
  exact Module.Projective.of_split v q hv

#print axioms actualFiniteProjective_of_principal_localizedCover
end HigherReconstruction.D5ActualAffine
end
