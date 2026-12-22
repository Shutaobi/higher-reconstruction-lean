import HigherReconstruction.HRMarkedCFOriginalS2RefilledOuterPrefixes31
import HigherReconstruction.HRMarkedCFOriginalS2OuterBodyDebit31
import HigherReconstruction.HRMarkedCFOriginalS2InnerOperatorPhase31

/-! The true outer parent crossing is the same actual quotient
crossing plus the extra target derivative sign inside its original
marked cluster, only when that actual edge is reattached there. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1850000

theorem cfOriginalS2OuterOperatorPhase31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : CFOriginalS2OutsideAxis31 F L h) (r : Option I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j∈F.aerials, s (j,none)=0) :
    cfActualArcRankCrossSign31 (cfOriginalS2ExpandedAddress31 F L)
        (cfOriginalS2RefillOutsideArc31 F L h i (u i)) r s d =
      cfActualFactorArcPhase31 ((cfActualOutsideFactor31 F L h).factor.edge i) r
        (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d) -
      axisDegree r*cfOriginalS2OuterRefillPrefixAt31 F L h d u i := by
  let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
  let e := (cfActualOutsideFactor31 F L h).factor.edge i
  let d' := cfActualArcBody31 a r d
  let z := cfOriginalS2RefilledSourceVertex31 F L h i
  have hz : (cfOriginalS2OuterVertexEquiv31 F L).symm (some z) = .inl e.1 :=
    cfOriginalS2RefilledSourceVertex_outer31 F L h i
  have hZ : z.val = .inl a.1 := cfOriginalS2RefilledSourceVertex_read31 F L h u i
  have hT := cfOriginalS2RefilledTargetPrefix31 F L h s d zero u i
  have hS := cfOriginalS2RefilledSourcePrefix31 F L h s d' zero u i
  have hd := cfOriginalS2OuterBody_step31 F L h u i r d
  have hs : cfOriginalS2OuterBlockDegree31 F L d' (.inl e.1) = d' (.inl a.1) := by
    rw [← hz,cfOriginalS2OuterBlockDegree_survivor31,hZ]
  have hQ := congrFun hd (Sum.inl e.1)
  change cfOriginalS2OuterBlockDegree31 F L d' (.inl e.1) =
    cfActualRankDebit31 (cfOriginalS2OuterBlockDegree31 F L d) e.2 (axisDegree r) (.inl e.1) at hQ
  rw [hs] at hQ
  change cfActualArcBody31 a r d (.inl a.1) =
    cfActualRankDebit31 (cfOriginalS2OuterBlockDegree31 F L d) e.2 (axisDegree r) (.inl e.1) at hQ
  simp only [cfActualArcRankCrossSign31,cfActualFactorArcPhase31]
  rw [hT,hS,hd,hQ]
  ring

#print axioms cfOriginalS2OuterOperatorPhase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
