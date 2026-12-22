import HigherReconstruction.HRMarkedCFOriginalS2ExpandedResidualPhase31
import HigherReconstruction.HRMarkedCFOriginalS2WholeInnerPhase31
import HigherReconstruction.HRMarkedCFOriginalS2AfterInnerRefillPhase31
import HigherReconstruction.HRMarkedCFOriginalS2WholeOuterPhase31
import HigherReconstruction.HRMarkedCFActualArcRankWordAppend31

/-! The relative phase of a live original S2 parent is independent
of the marked reattachment choice: the two appearances of the
same signed original Leibniz phase differ by an even multiple.
The fixed residue still retains the two genuine child phases, the
true initial vertex shuffle and the initial outer-prefix term. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} [DecidableEq I] [Fintype I]
set_option maxHeartbeats 2000000

def cfOriginalS2FactorResidualPhase31 (s : Axis b I → ℕ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair) : ℤ :=
  let S := (cfActualInnerFactor31 F L h).factor
  let T := (cfActualOutsideFactor31 F L h).factor
  let l := cfOriginalS2InnerParentColouredWord31 F L h ci
  let u := fun v => (cfOriginalS2MergedInput31 F L d e v).1
  let X := total s u
  let s' := cfActualArcStockAfter31 s l
  let d' := cfActualArcBodyAfter31 u l
  cfActualFactorPhaseWord31 S ci (cfOriginalS2InnerStock31 F L s) (cfOriginalS2InnerBody31 F L u) (cfActualFactorSlots31 S) -
    ((cfActualFactorSlots31 S).length:ℤ)*cfOriginalS2BeforeMarkSum31 F L X +
    cfActualFactorPhaseWord31 T co (cfOriginalS2OuterStock31 F L s') (cfOriginalS2OuterBlockDegree31 F L d')
      (cfActualFactorSlots31 T) -
    cfActualRankInvBilinear31 address (cfOriginalS2ExpandedAddress31 F L) X X

theorem cfOriginalS2FactorResidualPhase_read31 (s : Axis b I → ℕ)
    (ci : CFOriginalS2InnerAxis31 F L h → Option I) (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (d : CFOriginalS2InnerVertex31 F → Angle.Pair) (e : CFOriginalS2OuterVertex31 F → Angle.Pair)
    (live : consume s (cfActualArcSites31
      (cfOriginalS2InnerParentColouredWord31 F L h ci ++ cfOriginalS2OuterParentColouredWord31 F L h u co)) ≠ 0) :
    ∃ j : ℤ, cfOriginalS2ParentRelativePhase31 F L h s ci co u d e =
      cfOriginalS2FactorResidualPhase31 F L h s ci co d e+2*j := by
  let x := fun v => (cfOriginalS2MergedInput31 F L d e v).1
  let l := cfOriginalS2InnerParentColouredWord31 F L h ci
  let r := cfOriginalS2OuterParentColouredWord31 F L h u co
  let s' := cfActualArcStockAfter31 s l
  let d' := cfActualArcBodyAfter31 x l
  let P := cfOriginalS2RefillExponent31 F L h ci co u d
  have hz (i : Fin (b+1)) (hi : i∈F.aerials) : s' (i,none)=0 := by
    have ee := cfOriginalS2InnerCut_stock31 F L h s ci co u live i (none : Option I)
    simpa only [if_pos hi] using ee
  obtain ⟨j,hj⟩ := cfOriginalS2ExpandedResidualPhase31 F L h s ci co u d e live
  have hi := cfOriginalS2InnerParentWord_phase31 F L h ci s x
  have ho := cfOriginalS2OuterParentWord_phase31 F L h u co s' d' hz
  have hP := cfOriginalS2OutsideExtraPhase_atInnerCut31 F L h u ci co d e
  change _ = cfActualArcRankWordPhase31 (cfOriginalS2ExpandedAddress31 F L) s x (l++r) -
    cfActualRankInvBilinear31 address (cfOriginalS2ExpandedAddress31 F L) (total s x) (total s x) - P + 2*j at hj
  rw [cfActualArcRankWord_append31,hi,ho,hP] at hj
  refine ⟨j-P,?_⟩
  rw [hj,cfOriginalS2FactorResidualPhase31]
  ring

#print axioms cfOriginalS2FactorResidualPhase_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
