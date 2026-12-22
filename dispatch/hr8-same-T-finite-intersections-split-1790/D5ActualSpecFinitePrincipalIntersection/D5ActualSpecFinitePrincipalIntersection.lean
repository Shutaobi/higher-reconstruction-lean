import D5ActualAtlasFiniteIntersectionCore
import Mathlib.AlgebraicGeometry.Spec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Split 1782 principal chart source. All opens and maps are the literal originals. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

theorem nativeSpec_finitePrincipalIntersection {I : Type v} (A : CommRingCat.{u})
    (d : I → A) (s : Finset I) :
    nativeAtlasFiniteIntersection (X:=Spec A) (fun i => PrimeSpectrum.basicOpen (d i)) s =
      PrimeSpectrum.basicOpen (∏ i ∈ s, d i) := by
  classical
  unfold nativeAtlasFiniteIntersection
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty, Finset.prod_empty, PrimeSpectrum.basicOpen_one]
  | @insert i s hi ih =>
    simp only [Finset.inf_insert, Finset.prod_insert hi, PrimeSpectrum.basicOpen_mul, ih]


#print axioms nativeSpec_finitePrincipalIntersection
end HigherReconstruction.D5ActualAffine
end
