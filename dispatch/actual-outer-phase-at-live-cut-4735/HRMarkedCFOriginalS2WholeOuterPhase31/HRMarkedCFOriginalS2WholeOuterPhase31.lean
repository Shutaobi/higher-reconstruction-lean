import HigherReconstruction.HRMarkedCFOriginalS2OuterOperatorPhase31
import HigherReconstruction.HRMarkedCFOriginalS2OutsideExtraPhase31
import HigherReconstruction.HRMarkedCFActualFactorPhaseGraphRead31
import HigherReconstruction.HRMarkedCFActualArcRankWordTransport31

/-! The full actual outside parent phase equals the true original
outer factor phase minus the genuine accumulated marked prefix.
All parent stock/degree steps retain the fixed outside source order
and exhausted internal source stock. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} [DecidableEq I]
set_option maxHeartbeats 1850000

theorem cfOriginalS2OuterPhaseWord31 (u : CFOriginalS2RefillSelection31 F L h)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I)
    (s : Axis b I → ℕ) (d : Vertex b m → ℤ) (l : List (CFOriginalS2OutsideAxis31 F L h))
    (zero : ∀ j∈F.aerials, s (j,none)=0) :
    cfActualArcRankWordPhase31 (cfOriginalS2ExpandedAddress31 F L) s d
        (l.map (fun i => (cfOriginalS2RefillOutsideArc31 F L h i (u i),co i))) =
      cfActualFactorPhaseWord31 (cfActualOutsideFactor31 F L h).factor co (cfOriginalS2OuterStock31 F L s)
        (cfOriginalS2OuterBlockDegree31 F L d) l - cfOriginalS2OutsideExtraPhase31 F L h u co d l := by
  induction l generalizing s d with
  | nil => simp [cfActualArcRankWordPhase31,cfActualFactorPhaseWord31,cfOriginalS2OutsideExtraPhase31]
  | cons i l ih =>
    let a := cfOriginalS2RefillOutsideArc31 F L h i (u i)
    let s' := remaining s (a.1,co i)
    let d' := cfActualArcBody31 a (co i) d
    have hZ : ∀ j∈F.aerials, s' (j,none)=0 :=
      cfOriginalS2OutsideSpend_innerZero31 F L h u i (co i) s zero
    have hi := ih s' d' hZ
    simp only [List.map_cons,cfActualArcRankWordPhase31,cfActualFactorPhaseWord31,cfOriginalS2OutsideExtraPhase31]
    rw [cfOriginalS2OuterOperatorPhase31 F L h u i (co i) s d zero,hi,
      cfOriginalS2OuterStock_step31,cfOriginalS2OuterBody_step31]
    ring

theorem cfOriginalS2OuterParentWord_phase31 (u : CFOriginalS2RefillSelection31 F L h)
    (co : CFOriginalS2OutsideAxis31 F L h → Option I) (s : Axis b I → ℕ) (d : Vertex b m → ℤ)
    (zero : ∀ j∈F.aerials, s (j,none)=0) :
    let T := (cfActualOutsideFactor31 F L h).factor
    let l := cfActualFactorSlots31 T
    cfActualArcRankWordPhase31 (cfOriginalS2ExpandedAddress31 F L) s d
        (cfOriginalS2OuterParentColouredWord31 F L h u co) =
      cfActualFactorPhaseWord31 T co (cfOriginalS2OuterStock31 F L s) (cfOriginalS2OuterBlockDegree31 F L d) l -
        cfOriginalS2OutsideExtraPhase31 F L h u co d l :=
  cfOriginalS2OuterPhaseWord31 F L h u co s d (cfActualFactorSlots31 (cfActualOutsideFactor31 F L h).factor) zero

#print axioms cfOriginalS2OuterPhaseWord31
#print axioms cfOriginalS2OuterParentWord_phase31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
