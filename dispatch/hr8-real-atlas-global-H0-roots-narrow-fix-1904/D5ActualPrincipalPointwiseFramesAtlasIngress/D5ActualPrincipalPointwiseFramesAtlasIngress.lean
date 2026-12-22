import D5ActualPrincipalCoverAtlasEndIngress
import D5ActualPrincipalTrivializingRefinement

/-! An actual vector-bundle trivialization near each point of the same
original chart is enough to feed the existing ordinary atlas End entry.
No explicit universal determinant matrix, global choice of basis, or
another T is required by this ingress. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

def nativeOriginalChartSectionLocalizations_of_pointwiseActualFrames
    {X : Scheme.{u}} {A : CommRingCat.{u}} (j : Spec A ⟶ X) [IsOpenImmersion j]
    (T : X.Modules)
    (pointTrivial : ∀ x : X, x ∈ j.opensRange →
      ∃ (V : X.Opens) (_ : V ≤ j.opensRange) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualChartFreeRetract T V (Fin n))) :
    NativeOriginalChartSectionLocalizations j T := by
  classical
  let F := (nativeOriginalChart_exists_finitePrincipalFrames j T pointTrivial).some
  let I := {y : PrimeSpectrum A // y ∈ F.chosen}
  letI : Fintype I := inferInstance
  letI : DecidableEq I := Classical.decEq I
  exact nativeOriginalChartSectionLocalizations_of_trivializingCover j T
    (fun i : I => nativeActualChartBasicOpen j (F.coeff i)) F.coeff
    (fun i => nativeActualChartBasicOpen_le j (F.coeff i))
    (fun i => nativeActualChartBasicOpen_preimage j (F.coeff i))
    F.cover (fun i => Fin (F.rank i)) F.frame

#print axioms nativeOriginalChartSectionLocalizations_of_pointwiseActualFrames
end HigherReconstruction.D5ActualAffine
end
