import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import D5ActualOriginalOldSameUPairCommonFiniteSpan

/-! Read the one common finite family on each original old pair
as literal affine linear combinations of the actual section
maps. This is the oldSpan input of degreeOneCohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

local instance (W : (independentOldRawScheme K).Opens) : CommRing (chartRing W) :=
  show CommRing ((independentOldRawScheme K).presheaf.obj (op W) : Type u) from inferInstance

theorem nativeD5OriginalOldSameU_pairCommonFiniteReads
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (gen : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalOldSameUPairWindow K s
      Submodule.span (chartRing W) (Set.range (nativeActualFunctionalAt (T := U) W)) = ⊤) :
    ∃ (r : ℕ) (p : Fin r → (U ⟶ nativeStructureModule (independentOldRawScheme K))),
      ∀ s : Intersection 6 1,
        let W := nativeD5OriginalOldSameUPairWindow K s
        ∀ l : chartSections W U →ₗ[chartRing W] chartRing W,
          ∃ a : Fin r → chartRing W, ∀ x : chartSections W U,
            l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x := by
  obtain ⟨r,p,hp⟩ := nativeD5OriginalOldSameU_pairCommonFiniteSpan K U localRetracts gen
  refine ⟨r,p,?_⟩
  intro s
  let W := nativeD5OriginalOldSameUPairWindow K s
  let R := chartRing W
  let M := chartSections W U
  let g (i : Fin r) : M →ₗ[R] R := nativeActualFunctionalAt W (p i)
  change ∀ l : M →ₗ[R] R, ∃ a : Fin r → R, ∀ x : M, l x = ∑ i, a i * g i x
  intro l
  have hg : LinearMap.range (Fintype.linearCombination R g) = ⊤ :=
    (Fintype.range_linearCombination R g).trans (hp s)
  obtain ⟨a,ha⟩ := LinearMap.range_eq_top.mp hg l
  refine ⟨a, fun x => ?_⟩
  have eq : (∑ i : Fin r, a i • g i) = l :=
    (Fintype.linearCombination_apply R g a).symm.trans ha
  calc
    l x = (∑ i : Fin r, a i • g i) x := (LinearMap.congr_fun eq x).symm
    _ = ∑ i : Fin r, a i * g i x := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

#print axioms nativeD5OriginalOldSameU_pairCommonFiniteReads
end HigherReconstruction.D5ActualAffine
end
