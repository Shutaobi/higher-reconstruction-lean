import D5ActualPrincipalCoverFiniteProjective
import D5ActualChartPrincipalCoverDenominators
import D5ActualPrincipalCoverSectionLocalization
import D5ActualChartFreeRetractFiniteProjective
import D5ActualPrincipalTrivializingRefinement

/-! Apply finite projective descent to Γ(U,T) itself. The ring and
module arrows are the actual restrictions along original principal
images in the same affine chart in X; the local frame is that of the
same original T. The bundle is not replaced by a globally free model. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualChart_finiteProjective_of_finitePrincipalFrames
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (F : NativeOriginalChartFinitePrincipalFrames j T) :
    Module.Finite (chartRing j.opensRange) (chartSections j.opensRange T) ∧
      Module.Projective (chartRing j.opensRange) (chartSections j.opensRange T) := by
  classical
  let R : CommRingCat.{u} := X.presheaf.obj (op j.opensRange)
  let I := {x : PrimeSpectrum A // x ∈ F.chosen}
  letI : Fintype I := inferInstance
  letI : DecidableEq I := Classical.decEq I
  let V (i : I) := nativeActualChartBasicOpen j (F.coeff i)
  let h (i : I) : V i ≤ j.opensRange := nativeActualChartBasicOpen_le j (F.coeff i)
  let pre (i : I) : j ⁻¹ᵁ (V i) = PrimeSpectrum.basicOpen (F.coeff i) :=
    nativeActualChartBasicOpen_preimage j (F.coeff i)
  let D (i : I) : CommRingCat.{u} := X.presheaf.obj (op (V i))
  let N (i : I) : Type u := ↥(chartSections (V i) T)
  let a (i : I) : R := (nativeActualChartRingIso j).inv (F.coeff i)
  letI : ∀ i, Algebra R (D i) := fun i => (X.presheaf.map (homOfLE (h i)).op).hom.toAlgebra
  letI : ∀ i, Module R (N i) := fun i => nativeActualSectionModule j.opensRange (V i) (h i) T
  letI : ∀ i, Module (D i) (N i) := fun i =>
    (inferInstance : Module (chartRing (V i)) (chartSections (V i) T))
  letI : ∀ i, IsScalarTower R (D i) (N i) :=
    fun i => IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : ∀ i, IsLocalization (Submonoid.powers (a i)) (D i) :=
    fun i => nativeActualPrincipalOpenRing_localizes j (V i) (F.coeff i) (h i) (pre i)
  let r (i : I) : chartSections j.opensRange T →ₗ[R] N i :=
    nativeActualSectionsRestriction j.opensRange (V i) (h i) T
  letI : ∀ i, IsLocalizedModule (Submonoid.powers (a i)) (r i) := fun i =>
    nativeActualPrincipalSectionLocalization_of_trivializingCover j T V F.coeff h pre F.cover
      (fun t => Fin (F.rank t)) F.frame (V i) (F.coeff i) (h i) (pre i)
  have cover : Ideal.span (Set.range a) = ⊤ := nativeActualChartPrincipalDenominators_span_top j F.coeff F.cover
  have loc (i : I) : Module.Finite (D i) (N i) ∧ Module.Projective (D i) (N i) :=
    nativeActualChartFreeRetract_finite_projective (F.frame i) (V i) le_rfl
  change Module.Finite R (chartSections j.opensRange T) ∧
    Module.Projective R (chartSections j.opensRange T)
  exact actualFiniteProjective_of_principal_localizedCover (R := ↥R)
    (M := ↥(chartSections j.opensRange T)) (fun i => ↥(D i)) N a cover r
    (fun i => (loc i).1) (fun i => (loc i).2)

theorem nativeActualChart_finiteProjective_of_pointwiseActualFrames
    (j : Spec A ⟶ X) [IsOpenImmersion j] (T : X.Modules)
    (pointTrivial : ∀ x : X, x ∈ j.opensRange →
      ∃ (V : X.Opens) (_ : V ≤ j.opensRange) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualChartFreeRetract T V (Fin n))) :
    Module.Finite (chartRing j.opensRange) (chartSections j.opensRange T) ∧
      Module.Projective (chartRing j.opensRange) (chartSections j.opensRange T) :=
  nativeActualChart_finiteProjective_of_finitePrincipalFrames j T
    ((nativeOriginalChart_exists_finitePrincipalFrames j T pointTrivial).some)

#print axioms nativeActualChart_finiteProjective_of_finitePrincipalFrames
#print axioms nativeActualChart_finiteProjective_of_pointwiseActualFrames
end HigherReconstruction.D5ActualAffine
end
