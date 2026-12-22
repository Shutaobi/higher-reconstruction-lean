import HROriginalKMClosedNormalizationCechPolynomialCochain
import HROriginalKMClosedFirstRatioTorusNormalize

/-! Lift the compatible normalization cochain to genuine sections
on the six original nonreduced affine charts. This leaf proves
all five component reads, not yet the pairwise nil-difference
that later consumes the actual Čech nil calculation. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMClosedSixthMixedLaurent HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

structure ClosedNativeNormalizationActualCochain (s : ClosedNativeNormalizationZero K) : Type u where
  sections : ActualClosedFibreCechZero K c i hi
  left : ∀ j : Fin 4, closedVActualLeftBranch K c i hi j (sections.v j.castSucc) = s.L j
  right : ∀ j : Fin 4, closedVActualRightBranch K c i hi j (sections.v j.succ) = s.R j
  fifthLeft : closedSixthFieldPolynomialEquiv K c i hi sections.sixth = s.fifthLeft
  fifthTwo : closedVActualTranslatedTwo K c i hi (sections.v 2) = s.fifthTwo
  fifthThree : closedVActualTranslatedThree K c i hi (sections.v 3) = s.fifthThree
  fifthTorus : ∀ r : Fin 5, (r=0 ∨ r=1 ∨ r=4) →
    closedFirstRatioFromV K c i hi r (sections.v r) = s.fifthTorus r

theorem closedNativeNormalizationActualCochain_lift (s : ClosedNativeNormalizationZero K)
    (h : ∀ j, closedNativeNormalizationNodeDefect K s j = 0)
    (h₃ : closedNativeNormalizationVThreeDefect K s = 0) :
    Nonempty (ClosedNativeNormalizationActualCochain K c i hi s) := by
  obtain ⟨v⟩ := closedNativeNormalizationPolynomialCochain_exists K c i hi s h h₃
  let E := closedSixthFieldPolynomialEquiv K c i hi
  let t : ActualClosedFibreCechZero K c i hi :=
    ⟨fun r => closedVActualPolynomialRead K c i hi r (v.P r), E.symm s.fifthLeft⟩
  refine ⟨⟨t,?_,?_,E.apply_symm_apply _,?_,?_,?_⟩⟩
  · intro j
    have hm : closedVActualLeftBranch K c i hi j (t.v j.castSucc) =
        closedVAxisRead K false 0 (v.P j.castSucc) :=
      closedVActualBranchRead_poly K c i hi j.castSucc _ _ (v.P j.castSucc)
    exact hm.trans (v.left j)
  · intro j
    have hm : closedVActualRightBranch K c i hi j (t.v j.succ) =
        closedVAxisRead K true 0 (v.P j.succ) :=
      closedVActualBranchRead_poly K c i hi j.succ _ _ (v.P j.succ)
    exact hm.trans (v.right j)
  · have hm : closedVActualTranslatedTwo K c i hi (t.v 2) = closedVAxisRead K true 1 (v.P 2) :=
      closedVActualBranchRead_poly K c i hi 2 _ _ (v.P 2)
    exact hm.trans v.fifthTwo
  · have hm : closedVActualTranslatedThree K c i hi (t.v 3) = closedVAxisRead K false 1 (v.P 3) :=
      closedVActualBranchRead_poly K c i hi 3 _ _ (v.P 3)
    exact hm.trans v.fifthThree
  · intro r hr
    exact (closedFirstRatioFromV_poly K c i hi r (v.P r)).trans (v.fifthTorus r hr)

theorem closedNativeNormalizationActualCochain_from_cocycle (z : ActualClosedFibreCechOne K c i hi)
    (hz : PublishedClosedFibreAffineCocycle K c i hi z) :
    ∃ n : ClosedNativeNormalizationCechSolution K c i hi z,
      Nonempty (ClosedNativeNormalizationActualCochain K c i hi n.sections) := by
  obtain ⟨n⟩ := closedNativeNormalizationCech_solve K c i hi z hz
  exact ⟨n,closedNativeNormalizationActualCochain_lift K c i hi n.sections n.nodes n.repeatedNode⟩

#print axioms closedNativeNormalizationActualCochain_lift
#print axioms closedNativeNormalizationActualCochain_from_cocycle
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
