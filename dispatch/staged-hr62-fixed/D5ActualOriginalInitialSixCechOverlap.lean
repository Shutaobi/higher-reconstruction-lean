import D5ActualOriginalSixLocalizedFaces
import D5ActualCechOriginalOverlapFromPrincipalAtlas

/-! Exact zero-slot overlaps of the old original six-cover, for
its fixed old sheaf, from its actual scheme overlaps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixChartActualPrincipalRings
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalSixCechZeroOverlap (T : (literalSixChartScheme K).Modules)
    (hT : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    (s t : Intersection 6 0) :
    NativeOriginalAtlasOverlapData T
      (nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) s)
      (nativeActualCechZeroOpen (nativeD5OriginalSixOrderedAtlas K) t) := by
  let R := fun a : Fin 6 => originalSixChartRing K (nativeD5SixChartIndex a)
  let j : ∀ a : Fin 6, Spec (R a) ⟶ literalSixChartScheme K :=
    fun a => originalSixChartOpen K (nativeD5SixChartIndex a)
  letI : ∀ a, IsOpenImmersion (j a) := fun a => nativeD5OriginalSixChartOpen K (nativeD5SixChartIndex a)
  exact nativeActualCechZeroOverlap_of_principalAtlas T (nativeD5OriginalSixOrderedAtlas K) R j
    (fun _ => rfl)
    (fun a b => originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b))
    (nativeD5OriginalSixPair_preimage K) hT s t

#print axioms nativeD5OriginalSixCechZeroOverlap
end HigherReconstruction.D5ActualAffine
end
