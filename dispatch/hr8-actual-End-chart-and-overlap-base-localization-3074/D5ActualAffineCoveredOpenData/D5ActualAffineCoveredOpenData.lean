import D5ActualPrincipalAtlasOverlapData

/-! Local frames of the very same original T restrict to a new *actual*
affine open inside its covered locus. No new bundle, no assertion that
a cut is affine, and no choice of a basis over its whole ring. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {T : X.Modules} {I : Type v}

theorem nativeActualPointwiseSplit_of_covered_open
    (W : X.Opens) (U : I → X.Opens) (cover : W ≤ ⨆ i, U i)
    (point : ∀ i, NativeActualTPointwiseSplit T (U i)) :
    NativeActualTPointwiseSplit T W := by
  intro x hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp (cover hx)
  obtain ⟨V, _, hvx, n, ⟨F⟩⟩ := point i x hi
  exact ⟨V ⊓ W, inf_le_right, ⟨hvx, hx⟩, n, ⟨F.onSubopen inf_le_left⟩⟩

def nativeActualAffineCoveredOpenData
    {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j] (W : X.Opens)
    (same : j.opensRange = W) (U : I → X.Opens) (cover : W ≤ ⨆ i, U i)
    (point : ∀ i, NativeActualTPointwiseSplit T (U i)) :
    NativeOriginalAtlasOverlapData T W W := by
  have frames : NativeActualTPointwiseSplit T j.opensRange :=
    same.symm ▸ nativeActualPointwiseSplit_of_covered_open W U cover point
  exact { ring := A, j := j, immersion := inferInstance
          range := same.trans (inf_idem W).symm
          locality := nativeOriginalChartSectionLocalizations_of_pointwiseActualFrames j T frames }

#print axioms nativeActualPointwiseSplit_of_covered_open
#print axioms nativeActualAffineCoveredOpenData
end HigherReconstruction.D5ActualAffine
end
