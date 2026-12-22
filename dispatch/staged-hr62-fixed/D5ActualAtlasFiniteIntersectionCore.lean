import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Data.Finset.Lattice.Fold

/-! Split 1782 principal chart source. All opens and maps are the literal originals. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open scoped BigOperators
universe u v

def nativeAtlasFiniteIntersection {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) (s : Finset I) : X.Opens :=
  s.inf U

theorem nativeAtlasFiniteIntersection_le {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) {s : Finset I} {i : I} (hi : i ∈ s) :
    nativeAtlasFiniteIntersection U s ≤ U i :=
  Finset.inf_le hi

theorem nativeAtlasFiniteIntersection_subset {X : Scheme.{u}} {I : Type v}
    (U : I → X.Opens) {s t : Finset I} (h : s ⊆ t) :
    nativeAtlasFiniteIntersection U t ≤ nativeAtlasFiniteIntersection U s :=
  Finset.inf_mono h


#print axioms nativeAtlasFiniteIntersection_le
#print axioms nativeAtlasFiniteIntersection_subset
end HigherReconstruction.D5ActualAffine
end
