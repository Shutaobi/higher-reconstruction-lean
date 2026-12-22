import D5ActualOriginalSameUExtAnchorInclusionRetractRestriction
import D5ActualOriginalOldSameUExtFromPointTupleNativeAnchorPair

/-! The literal pair and its inverse commute with the same native
open restriction inside one anchor. These are the native sections
of the extension used by old reflection; no old transport or
cohomology assertion is made. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
variable (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
variable {V W : (literalSixChartScheme K).Opens} (h : W ≤ V)
variable (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)

theorem nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap_restrict
    (x : chartSections V (nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc).middle) :
    let T := nativeD5OriginalOldSameUPointBundle K U
    let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
    let d : op V ⟶ op W := (homOfLE h).op
    let l := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc V a ha
    let r := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc W a (h.trans ha)
    r (S.middle.val.map d x) = (T.val.map d (l x).1, T.val.map d (l x).2) := by
  intro T S d l r
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  apply Prod.ext
  · exact (nativeD5OriginalSameUExtAnchorInclusionRetract_restrict K T z h a ha x).symm
  · exact PresheafOfModules.naturality_apply S.quotient.val d x

theorem nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv_symm_restrict
    (z : chartSections V (nativeD5OriginalOldSameUPointBundle K U) × chartSections V (nativeD5OriginalOldSameUPointBundle K U)) :
    let T := nativeD5OriginalOldSameUPointBundle K U
    let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
    let d : op V ⟶ op W := (homOfLE h).op
    let eV := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv K U c hc V a ha
    let eW := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv K U c hc W a (h.trans ha)
    S.middle.val.map d (eV.symm z) = eW.symm (T.val.map d z.1, T.val.map d z.2) := by
  intro T S d eV eW
  apply eW.injective
  calc
    _ = (T.val.map d (eV (eV.symm z)).1, T.val.map d (eV (eV.symm z)).2) :=
      nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap_restrict K U c hc h a ha (eV.symm z)
    _ = (T.val.map d z.1, T.val.map d z.2) := by rw [eV.apply_symm_apply]
    _ = _ := (eW.apply_symm_apply (T.val.map d z.1, T.val.map d z.2)).symm

#print axioms nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap_restrict
#print axioms nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairEquiv_symm_restrict
end HigherReconstruction.D5ActualAffine
end
