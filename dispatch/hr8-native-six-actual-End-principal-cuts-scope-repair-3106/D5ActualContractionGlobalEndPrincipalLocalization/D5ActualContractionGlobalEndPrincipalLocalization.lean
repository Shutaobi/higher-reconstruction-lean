import D5ActualContractionCutAffineChartData
import D5ActualContractionActualCutPairEndLocalization
import D5ActualAffineCoveredOpenData
import D5ActualGlobalEndLocalizationFromActualCut

/-! Global End localizes on a genuine affine inverse principal cut
of this actual finite atlas. The cut chart and all pair faces are
constructed from the original atlas, denoms and same bundle. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {R C : CommRingCat.{u}} {I : Type v} [Fintype I] [DecidableEq I]

theorem nativeActualContractionEnd_eval_localizes_on_affine_principal_cut
    (π : X ⟶ Spec R) (T : X.Modules) (e : R)
    (A : I → CommRingCat.{u}) (j : ∀ i, Spec (A i) ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (coverU : (⨆ i, (j i).opensRange) = ⊤)
    (b : ∀ i, R ⟶ A i) (read : ∀ i, j i ≫ π = Spec.map (b i))
    (d : ∀ i, I → A i)
    (pair : ∀ i i', (j i) ⁻¹ᵁ (j i').opensRange = PrimeSpectrum.basicOpen (d i i'))
    (point : ∀ i, NativeActualTPointwiseSplit T (j i).opensRange)
    (k : Spec C ⟶ X) [IsOpenImmersion k]
    (cut : π ⁻¹ᵁ (PrimeSpectrum.basicOpen e) = k.opensRange) :
    let a := nativeActualContractionGammaHom π
    let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
    letI : Algebra R (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : Algebra R (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra a W T
    IsLocalizedModule (Submonoid.powers e) (nativeActualGlobalEnd_evalAlg a W T).toLinearMap := by
  let a := nativeActualContractionGammaHom π
  let W := π ⁻¹ᵁ (PrimeSpectrum.basicOpen e)
  let U (i : I) := (j i).opensRange
  let V := nativeActualCutCover W U
  let O (i j' : I) : NativeOriginalAtlasOverlapData T (U i) (U j') :=
    nativeActualPrincipalAtlasOverlapData T (U i) (U j') (j i) rfl (d i j') (pair i j') (point i)
  let P (i j' : I) : NativeOriginalAtlasOverlapData T (V i) (V j') :=
    nativeActualContractionCutAffineOverlapData π (j i) (b i) (read i) e
      (U j') (d i j') (pair i j') (point i)
  have coverW : W ≤ ⨆ i, U i := (le_top : W ≤ (⊤ : X.Opens)).trans (le_of_eq coverU.symm)
  let F := nativeActualAffineCoveredOpenData k W cut.symm U coverW point
  let le (i : I) : V i ≤ U i := inf_le_right
  let hW (i : I) : V i ≤ W := inf_le_left
  have coverV : W ≤ ⨆ i, V i :=
    nativeActualCutCover_covers (⊤ : X.Opens) W le_top U (le_of_eq coverU.symm)
  exact nativeActualGlobalEnd_eval_localizes_from_actual_cut a (Submonoid.powers e) U V le hW
    coverU coverV (fun i => O i i) (fun i => P i i) O P F
    (fun i => nativeActualContractionEnd_localizes_on_chart_cut (j i) π (b i) (read i) e (O i i) (point i))
    (fun i j' => nativeActualContractionEnd_localizes_on_actual_cut_pair π e U (i,j') (j i) rfl
      (b i) (read i) (d i j') (pair i j') (O i j').itsIntersection (point i))

#print axioms nativeActualContractionEnd_eval_localizes_on_affine_principal_cut
end HigherReconstruction.D5ActualAffine
end
