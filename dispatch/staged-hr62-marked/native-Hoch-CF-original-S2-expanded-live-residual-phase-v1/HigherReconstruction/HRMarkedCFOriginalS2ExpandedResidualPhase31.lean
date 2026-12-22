import HigherReconstruction.HRMarkedCFOriginalS2ParentRelativePhase31
import HigherReconstruction.HRMarkedCFOriginalS2ExpandedAddressInversion31
import HigherReconstruction.HRMarkedCFActualArcOutputBodyRead31
import HigherReconstruction.HRMarkedCFActualArcRankWordTransport31

/-! For the live true reattached parent, transport τ to the original
expanded order. Its output transport cancels exactly the already
verified final vertex shuffle. What remains is the input reordering,
the true expanded-order edge phase, and the original refill phase.
This still does not assume the subsequent two-factor phase comparison. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {I : Type} [DecidableEq I] [Fintype I]
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1650000

theorem cfOriginalS2ExpandedResidualPhase31 (s : Axis b I → ℕ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (live : consume s (cfActualArcSites31
      (cfOriginalS2InnerParentColouredWord31 F L h ci ++
        cfOriginalS2OuterParentColouredWord31 F L h u co)) ≠ 0) :
    let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
    let d' := fun v => (cfOriginalS2MergedInput31 F L d e v).1
    let R := cfOriginalS2ExpandedAddress31 F L
    let X := total s d'
    ∃ j : ℤ, cfOriginalS2ParentRelativePhase31 F L h s ci co u d e =
      cfActualArcRankWordPhase31 R s d' w - cfActualRankInvBilinear31 address R X X -
          cfOriginalS2RefillExponent31 F L h ci co u d + 2*j := by
  dsimp only
  let w := cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co
  let z := cfOriginalS2MergedInput31 F L d e
  let d' := fun v => (z v).1
  let R := cfOriginalS2ExpandedAddress31 F L
  let X := total s d'
  let Y := fun v => (cfActualArcOutputBidegree31 w z v).1
  obtain ⟨j,hj⟩ := cfActualArcRankWordTransport31 address R address_injective
    (cfOriginalS2ExpandedAddress_inj31 F L) s d' w live
  dsimp only at hj
  have hy : total (cfActualArcStockAfter31 s w) (cfActualArcBodyAfter31 d' w) = Y :=
    cfActualArcLiveOutput_read31 s z w live
  rw [cfActualArcRankWord_default31,hy] at hj
  have hs := cfOriginalS2ExpandedRank_readsInversion31 F L Y
  use j
  change cfActualArcWordExponent31 s d' w +
      (cfActualVertexInv31 Y (vertices b m)-cfActualVertexInv31 Y (cfOriginalS2ExpandedVertexOrder31 F L)) -
        cfOriginalS2RefillExponent31 F L h ci co u d =
    cfActualArcRankWordPhase31 R s d' w - cfActualRankInvBilinear31 address R X X -
      cfOriginalS2RefillExponent31 F L h ci co u d+2*j
  rw [hs]
  linear_combination hj

#print axioms cfOriginalS2ExpandedResidualPhase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
