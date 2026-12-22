import HROriginalKMClosedNormalizationCechActualCochain
import HROriginalKMClosedFifthNativeCechReads

/-! The true original degree-one remainder after the locally
lifted normalized solutions. First verify actual signed vanishing
on the four chain pair restrictions and on the fifth component's
whole right pair. The common torus restrictions are separate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalPublishedNamedFibre
open HROriginalKMClosedAdjacentVPair HROriginalKMClosedSixthMixedLaurent
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualRemainderPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

def closedNativeActualRemainder (z : ActualClosedFibreCechOne K c i hi)
    (w : ActualClosedFibreCechZero K c i hi) : ActualClosedFibreCechOne K c i hi where
  vv r t h := z.vv r t h - actualClosedFibreCechVV K c i hi w r t
  sixth r := z.sixth r - actualClosedFibreCechSixth K c i hi w r

theorem closedNativeActualRemainder_chain (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections)
    (j : Fin 4) (h : j.castSucc < j.succ) :
    closedVChainPairTorus K c i hi j ((closedNativeActualRemainder K c i hi z w.sections).vv j.castSucc j.succ h) = 0 := by
  let E := closedVChainPairTorus K c i hi j
  change E (z.vv j.castSucc j.succ h -
    (closedVAdjSnd K c i hi j (w.sections.v j.succ) - closedVAdjFst K c i hi j (w.sections.v j.castSucc))) = 0
  rw [E.map_sub, E.map_sub]
  have hL : E (closedVAdjFst K c i hi j (w.sections.v j.castSucc)) =
      closedVReferenceRead K (n.sections.L j) :=
    (closedVChainPairTorus_fst K c i hi j (w.sections.v j.castSucc)).trans (congrArg (closedVReferenceRead K) (w.left j))
  have hR : E (closedVAdjSnd K c i hi j (w.sections.v j.succ)) =
      closedVReferenceNegative K (n.sections.R j) :=
    (closedVChainPairTorus_snd K c i hi j (w.sections.v j.succ)).trans (congrArg (closedVReferenceNegative K) (w.right j))
  have hC : closedVReferenceNegative K (n.sections.R j) - closedVReferenceRead K (n.sections.L j) =
      E (z.vv j.castSucc j.succ h) := n.chain j
  rw [hL,hR,hC,sub_self]

theorem closedNativeActualRemainder_fifth_right (z : ActualClosedFibreCechOne K c i hi)
    (n : ClosedNativeNormalizationCechSolution K c i hi z)
    (w : ClosedNativeNormalizationActualCochain K c i hi n.sections) :
    closedVTranslatedOverlapRead K c i hi ((closedNativeActualRemainder K c i hi z w.sections).vv 2 3 (by decide)) = 0 := by
  let E := closedVTranslatedOverlapRead K c i hi
  let f : ClosedVField K c i hi (2 : Fin 5) →+*
      originalSixFieldPair K c i hi (residue c) (some 2) (some 3) := closedVAdjFst K c i hi 2
  let g : ClosedVField K c i hi (3 : Fin 5) →+*
      originalSixFieldPair K c i hi (residue c) (some 2) (some 3) := closedVAdjSnd K c i hi 2
  change E (z.vv 2 3 (by decide) - (g (w.sections.v 3) - f (w.sections.v 2))) = 0
  rw [E.map_sub, E.map_sub]
  have h₂ : E (f (w.sections.v 2)) = n.sections.fifthTwo :=
    (closedVTranslatedOverlapRead_fst K c i hi (w.sections.v 2)).trans w.fifthTwo
  have h₃ : E (g (w.sections.v 3)) = n.sections.fifthThree :=
    (closedVTranslatedOverlapRead_snd K c i hi (w.sections.v 3)).trans w.fifthThree
  rw [h₂,h₃,n.rightPair,sub_self]

#print axioms closedNativeActualRemainder_chain
#print axioms closedNativeActualRemainder_fifth_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
