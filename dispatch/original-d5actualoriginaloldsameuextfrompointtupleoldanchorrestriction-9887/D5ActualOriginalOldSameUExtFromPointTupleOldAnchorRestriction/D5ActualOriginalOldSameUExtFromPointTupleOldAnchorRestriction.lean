import D5ActualOriginalOldSameUExtReflectedSectionReadRestriction
import D5ActualOriginalOldSameUExtFromPointTupleNativeAnchorRestriction

/-! The literal old anchor pair of the 9827 reflected extension,
using the already fixed counit. Its second component is the
reflected q on the actual old open. The pair commutes with restriction
inside that anchor. This is not a global splitting. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable (c : NativeD5OriginalEndCechAllTupleSlots K (nativeD5OriginalOldSameUPointBundle K U) 1)
variable (hc : nativeD5OriginalEndCechAllTupleDifferential K (nativeD5OriginalOldSameUPointBundle K U) 1 c = 0)
variable (V : (literalSixChartScheme K).Opens)

def nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).middle) :
    chartSections (nativeD5OriginalOldOpenOfNative K V) U ×
      chartSections (nativeD5OriginalOldOpenOfNative K V) U :=
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let hz := nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc
  nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc V a ha
    (nativeD5OriginalOldSameUExtReflectedSectionRead K U z hz V x)

theorem nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair_snd
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).middle) :
    (nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair K U c hc V a ha x).2 =
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).quotient.val.app
        (op (nativeD5OriginalOldOpenOfNative K V)) x := by
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let hz := nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc
  exact (nativeD5OriginalOldSameUExtReflected_quotient_sectionRead K U z hz V x).symm

theorem nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair_restrict
    {W : (literalSixChartScheme K).Opens} (h : W ≤ V)
    (a : Fin 6) (ha : V ≤ nativeD5OriginalSixOrderedAtlas K a)
    (x : chartSections (nativeD5OriginalOldOpenOfNative K V)
      (nativeD5OriginalOldSameUExt_fromPointTuple K U c hc).middle) :
    let R := nativeD5OriginalOldSameUExt_fromPointTuple K U c hc
    let d' := (homOfLE (nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h)).op
    let p := nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair K U c hc V a ha
    nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair K U c hc W a (h.trans ha)
        (R.middle.val.map d' x) = (U.val.map d' (p x).1, U.val.map d' (p x).2) := by
  let z := nativeD5OriginalCechAllTupleModuleToFiniteSlots K (nativeD5OriginalOldSameUPointEnd K U) 1 c
  let hz := nativeD5OriginalOldSameUEnd_pointTupleFiniteProjection_closed K U c hc
  let T := nativeD5OriginalOldSameUPointBundle K U
  let S := nativeD5OriginalOldSameUExt_nativeFromPointTuple K U c hc
  let R := nativeD5OriginalOldSameUExt_fromPointTuple K U c hc
  let d : op V ⟶ op W := (homOfLE h).op
  let d' : op (nativeD5OriginalOldOpenOfNative K V) ⟶ op (nativeD5OriginalOldOpenOfNative K W) :=
    (homOfLE (nativeD5OriginalOldOpenOfNative_mono_forSectionRead K h)).op
  let readV := nativeD5OriginalOldSameUExtReflectedSectionRead K U z hz V
  let readW := nativeD5OriginalOldSameUExtReflectedSectionRead K U z hz W
  let pV := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc V a ha
  let pW := nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap K U c hc W a (h.trans ha)
  have hr : readW (R.middle.val.map d' x) = S.middle.val.map d (readV x) :=
    nativeD5OriginalOldSameUExtReflectedSectionRead_restrict K U z hz h x
  change pW (readW (R.middle.val.map d' x)) =
    (U.val.map d' (pV (readV x)).1, U.val.map d' (pV (readV x)).2)
  calc
    _ = pW (S.middle.val.map d (readV x)) :=
      congrArg (fun y : chartSections W S.middle => pW y) hr
    _ = (T.val.map d (pV (readV x)).1, T.val.map d (pV (readV x)).2) :=
      nativeD5OriginalOldSameUExt_nativeFromPointTuple_anchorPairMap_restrict K U c hc h a ha (readV x)
    _ = _ := Prod.ext
      (nativeD5OriginalOldSameU_transport_restriction_read K U h (pV (readV x)).1)
      (nativeD5OriginalOldSameU_transport_restriction_read K U h (pV (readV x)).2)

#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair
#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair_snd
#print axioms nativeD5OriginalOldSameUExt_fromPointTuple_oldAnchorPair_restrict
end HigherReconstruction.D5ActualAffine
end
