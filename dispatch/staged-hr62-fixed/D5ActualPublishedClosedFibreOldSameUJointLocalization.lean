import D5ActualPublishedClosedFibreOldAnchorPrincipalOverlap
import D5ActualPublishedClosedFibreOldWindowScalar
import D5ActualAtlasFiniteFaceJointLocalization

/-! Localize the exact old coefficients of the nonreduced fibre atlas.
The only bundle input is an actual pointwise finite frame/retract
on the old U. The common denominator comes from the same original
principal atlas and both restrictions are the genuine sheaf maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas HROriginalKMSixChartSurfaceRingDiagram
open HROriginalKMSixChartActualPrincipalRings HROriginalKMCompletedAffineOverIndependentOld
open HROriginalPublishedNamedFibre
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

theorem nativeD5OriginalKappaOldFiniteFace_jointLocalization
    (pt : NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens))
    {s t : Finset (Fin 6)} (hs : s.Nonempty) (h : s ⊆ t) :
    let W := actualOldKappaFiniteWindow K (s.image nativeD5SixChartIndex)
    let Z := actualOldKappaFiniteWindow K (t.image nativeD5SixChartIndex)
    let l : Z ≤ W := actualOldKappaFiniteWindow_le K (Finset.image_subset_image h)
    ∃ S : Submonoid (chartRing W),
      NativeActualRingLocalizes W Z l S ∧ NativeActualModuleLocalizes W Z l U S := by
  let X := independentOldRawScheme K
  let C (j : Fin 6) : X.Opens := actualOldKappaChartWindow K (nativeD5SixChartIndex j)
  let Q (W Z : X.Opens) : Prop := ∀ l : Z ≤ W, ∃ S : Submonoid (chartRing W),
    NativeActualRingLocalizes W Z l S ∧ NativeActualModuleLocalizes W Z l U S
  have hsupp (q : Finset (Fin 6)) :
      nativeAtlasFiniteIntersection C q = actualOldKappaFiniteWindow K (q.image nativeD5SixChartIndex) := by
    rw [actualOldKappaFiniteWindow, Finset.inf_image]
    rfl
  obtain ⟨a, ha⟩ := hs
  let A := originalSixChartRing K (nativeD5SixChartIndex a)
  let j : Spec A ⟶ X := originalSixChartIntoIndependentOld K (nativeD5SixChartIndex a)
  letI : IsOpenImmersion j := nativeD5OriginalKappaOldAnchor_open K a
  have same : C a = j.opensRange := nativeD5OriginalKappaOldAnchor_range K a
  let d (b : Fin 6) : A := originalSixPairFstDen K (nativeD5SixChartIndex a) (nativeD5SixChartIndex b)
  have principal (b : Fin 6) : j ⁻¹ᵁ C b = PrimeSpectrum.basicOpen (d b) :=
    nativeD5OriginalKappaOldAnchor_pair_preimage K a b
  have qgood : Q (nativeAtlasFiniteIntersection C s) (nativeAtlasFiniteIntersection C t) := by
    intro l
    let S := nativeActualFiniteFaceSubmonoid C s t ha j same d (fun b _ => principal b)
    exact ⟨S, nativeActualFiniteFace_jointLocalization C s t ha h j same d
      (fun b _ => principal b) U (pt.onSubopen le_top)⟩
  exact ((congrArg₂ Q (hsupp s) (hsupp t)).mp qgood)
    (actualOldKappaFiniteWindow_le K (Finset.image_subset_image h))

#print axioms nativeD5OriginalKappaOldFiniteFace_jointLocalization
end HigherReconstruction.D5ActualAffine
end
