import D5ActualOriginalKMExtendedMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The literal affine D5 CBH parameter space: the extending
coordinate is included and the single relation uses the true
highest-root dimensions, with no implicit normalization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase
open scoped BigOperators
universe u v

def actualD5FiniteTraceSum {R : Type u} [CommRing R] (z : Fin 5 → R) : R :=
  z 0 + 2*z 1 + 2*z 2 + z 3 + z 4

theorem actualD5FiniteTraceSum_map {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (f : R →+* S) (z : Fin 5 → R) :
    f (actualD5FiniteTraceSum z) = actualD5FiniteTraceSum (f ∘ z) := by
  simp only [actualD5FiniteTraceSum, Function.comp_apply, map_add, map_mul, map_ofNat]

theorem actualD5FiniteTraceSum_highestRoot {R : Type u} [CommRing R] (z : Fin 5 → R) :
    actualD5FiniteTraceSum z = ∑ j : Fin 5, (Simples.θ j : R)*z j := by
  have h0 : Simples.θ 0 = 1 := rfl
  have h1 : Simples.θ 1 = 2 := rfl
  have h2 : Simples.θ 2 = 2 := rfl
  have h3 : Simples.θ 3 = 1 := rfl
  have h4 : Simples.θ 4 = 1 := rfl
  rw [Fin.sum_univ_five, h0, h1, h2, h3, h4]
  simp [actualD5FiniteTraceSum]

theorem actualD5AffineMoment_traceExpanded {R : Type u} [CommRing R] (b : Weyl.Vec R) :
    actualD5AffineMoment b none + actualD5FiniteTraceSum (fun j => actualD5AffineMoment b (some j)) = 0 := by
  change -(b 0+b 1) + ((b 0-b 1)+2*(b 1-b 2)+2*(b 2-b 3)+(b 3-b 4)+(b 3+b 4)) = 0
  ring

#print axioms actualD5FiniteTraceSum_highestRoot
#print axioms actualD5AffineMoment_traceExpanded
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
