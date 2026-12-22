import D5GeoKMUniversalOriginalVActualArbitraryTriple
import D5GeoKMOriginalResidualGraphRefinement

/-! Identify the larger original arbitrary-frame kernel cut with
localization of the *same whole original frame* at the same ambient
switched coordinates. This uses the real graph refinement and the
literal old evaluations, not a new abstract graph with an equivalent
dense ring. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal OriginalRatioAmbient
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalVArbitraryCommonDense_refine (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    (originalVArbitraryCommonDense K frame r J).comp
        (ambientOverlapRefinement K (actualOriginalVChangingSlots frame r) J hL) =
      originalVFrameDenseOnPivotOverlap K frame r := by
  let L := actualOriginalVChangingSlots frame r
  let a := ambientOverlapRefinement K L J hL
  let t := ambientProjectiveSwitch K L
  let G := localizedGraphGamma K r J
  let H := localizedGraphGamma K r L
  have ht : a.comp t = (partialAmbientSwitch K J L).comp a := by
    have h := ambientOverlapRefinement_switch K L J L hL (fun _ hx => hx)
    rw [partialAmbientSwitch_whole] at h
    exact h
  have hg : G.comp a = H := localizedGraphGamma_refinement K r L J hL
  apply RingHom.ext
  intro x
  have htx := DFunLike.congr_fun ht x
  change a (t x) = partialAmbientSwitch K J L (a x) at htx
  change G (partialAmbientSwitch K J L (a x)) = H (t x)
  exact (congrArg G htx.symm).trans (DFunLike.congr_fun hg (t x))

/-- Restricting the actual larger dense graph reading to all original
ambient polynomials gives literally the pre-existing arbitrary
frame's read, including its unprimed base and each projective ratio. -/
theorem originalVArbitraryCommonDense_original_read (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    (originalVArbitraryCommonDense K frame r J).comp (ambientOpen K J) =
      actualOriginalVFrameRead K frame := by
  let L := actualOriginalVChangingSlots frame r
  let a := ambientOverlapRefinement K L J hL
  let F := originalVArbitraryCommonDense K frame r J
  apply RingHom.ext
  intro x
  change F (ambientOpen K J x) = actualOriginalVFrameRead K frame x
  have h := DFunLike.congr_fun (originalVArbitraryCommonDense_refine K frame r J hL)
    (ambientOpen K L x)
  calc
    _ = F (a (ambientOpen K L x)) := congrArg F (ambientOverlapRefinement_read K L J hL x).symm
    _ = originalVFrameDenseOnPivotOverlap K frame r (ambientOpen K L x) := h
    _ = _ := DFunLike.congr_fun (actualOriginalVFrame_graph_overlap_read K frame r) x

def originalVArbitraryCommonCut_equiv_own_localization (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) :
    OriginalVArbitraryCommonCut K frame r J ≃+*
      ActualGraphCut.CutAway (actualOriginalVFrameRead K frame) (switchDenominator K J) :=
  ActualGraphCut.localAffineCutEquiv (actualOriginalVFrameRead K frame) (switchDenominator K J)
    (originalVArbitraryCommonDense K frame r J) (originalVArbitraryCommonDense_original_read K frame r J hL)

theorem originalVArbitraryCommonCut_reads_own_mk (frame : Fin 4 → Bool) (r : Fin 5)
    (J : Finset (Fin 4)) (hL : actualOriginalVChangingSlots frame r ⊆ J) (x : Ambient K) :
    originalVArbitraryCommonCut_equiv_own_localization K frame r J hL
        (Ideal.Quotient.mk (RingHom.ker (originalVArbitraryCommonDense K frame r J)) (ambientOpen K J x)) =
      algebraMap (ActualOriginalVFrameCut K frame)
        (ActualGraphCut.CutAway (actualOriginalVFrameRead K frame) (switchDenominator K J))
        (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K frame)) x) :=
  ActualGraphCut.localAffineCutEquiv_original (actualOriginalVFrameRead K frame) (switchDenominator K J)
    (originalVArbitraryCommonDense K frame r J) (originalVArbitraryCommonDense_original_read K frame r J hL) x

#print axioms originalVArbitraryCommonDense_refine
#print axioms originalVArbitraryCommonDense_original_read
#print axioms originalVArbitraryCommonCut_equiv_own_localization
#print axioms originalVArbitraryCommonCut_reads_own_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
