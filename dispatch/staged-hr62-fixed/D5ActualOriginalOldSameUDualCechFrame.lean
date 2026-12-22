import D5ActualOriginalOldSameUDualAmbientFrames
import D5ActualOriginalOldSameUOrderedSixFaceSpec
import D5ActualDualViaFunctionalBlockEvaluation
import D5ActualSameBundleDualSignedCech

/-! The actual chosen old bundle has the ordered same-dual Čech
frame on the six original opens transported to Y. The partner is
the constructed block dual, and the restriction is the original
pairing on those exact nonempty faces. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)

def nativeD5OriginalOldSameUDualCechFrame
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (W : (independentOldRawScheme K).Opens) (_ : x ∈ W) (r : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U W (Fin r))) :
    NativeActualDualCechFrame (nativeD5OriginalOldSameUOrderedSixCover K) U
      (nativeActualDualViaFunctionalBlock U) := by
  let Y := independentOldRawScheme K
  let C := nativeD5OriginalOldSameUOrderedSixCover K
  let N := nativeActualDualViaFunctionalBlock U
  let pt := nativeD5OriginalOldSameUFunctionalBlock_pointwise K U localRetracts
  let F (W : Y.Opens) : Type u :=
    { e : NativeActualChartDualFrame W N U //
      ∀ (y : chartSections W N) (x : chartSections W U),
        e y x = nativeActualDualBlockEvaluation U W y x }
  have d (s : Finset (Fin 6)) (hs : s.Nonempty) : F (nativeAtlasFiniteIntersection C s) := by
    let P := nativeD5OriginalOldSameUOrderedSixFaceSpec K s hs
    letI : IsOpenImmersion P.incl := P.isOpen
    have hW : P.incl.opensRange = nativeAtlasFiniteIntersection C s :=
      TopologicalSpace.Opens.ext P.range
    have hF : F P.incl.opensRange := by
      let pB := pt.onSubopen (show P.incl.opensRange ≤ (⊤ : Y.Opens) from le_top)
      refine ⟨(nativeActualDualViaFunctionalBlock_affineFrame P.incl U pB).val, ?_⟩
      exact nativeActualDualBlockEvaluation_affineFrame_read U P.incl pB
    exact (congrArg F hW).mp hF
  refine ⟨fun s hs => (d s hs).val, ?_⟩
  intro s t hs ht h y x
  let Ws := nativeAtlasFiniteIntersection C s
  let Wt := nativeAtlasFiniteIntersection C t
  let v : Wt ≤ Ws := nativeAtlasFiniteIntersection_subset C h
  let y' := nativeActualSectionsRestriction Ws Wt v N y
  let x' := nativeActualSectionsRestriction Ws Wt v U x
  let r := (Y.presheaf.map (homOfLE v).op).hom
  calc
    _ = nativeActualDualBlockEvaluation U Wt y' x' := (d t ht).property y' x'
    _ = r (nativeActualDualBlockEvaluation U Ws y x) := nativeActualDualBlockEvaluation_restrict U v y x
    _ = _ := congrArg r ((d s hs).property y x).symm

#print axioms nativeD5OriginalOldSameUDualCechFrame
end HigherReconstruction.D5ActualAffine
end
