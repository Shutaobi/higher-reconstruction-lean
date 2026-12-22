import HigherReconstruction.HRMarkedCFOriginalS2FactorIncomingWords31
import HigherReconstruction.HRMarkedCFOriginalS2OutsideMarkedSlots31

/-! In the literal ordered parent word, only arrows in the actual
marked outside slot list may hit a chosen original inside vertex.
Their original relative order and actual colours are kept. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type}
set_option maxHeartbeats 1450000

theorem cfOriginalS2OuterIncoming_insideFilter31 (u : CFOriginalS2RefillSelection31 F L h)
    (c : CFOriginalS2OutsideAxis31 F L h → Option I)
    (v : {a : Vertex b m // inside F.aerials F.grounds a}) :
    cfActualArcIncomingColours31 (cfOriginalS2OuterParentColouredWord31 F L h u c) v.val =
      ((cfOriginalS2OutsideMarkedSlots31 F L h).filter
        (fun i => (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val)).map c := by
  let T := (cfActualOutsideFactor31 F L h).factor
  let w : CFOriginalS2OuterVertex31 F := .inr (cfOriginalS2MarkedGround31 F L)
  let p : T.Axis → Bool := fun i =>
    decide ((cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val)
  let m : T.Axis → Bool := fun i => decide ((T.edge i).2 = w)
  have hh (i : T.Axis) : p i && m i = p i := by
    by_cases he : (cfOriginalS2RefillOutsideArc31 F L h i (u i)).2 = v.val
    · have hi := (cfOriginalS2OuterRefillTarget_marked31 F L h u i).mp (he.symm ▸ v.property)
      have ht : (T.edge i).2 = w := hi
      simp [p,m,he,ht]
    · simp [p,he]
  have hw : cfOriginalS2OutsideMarkedSlots31 F L h = (cfActualFactorSlots31 T).filter m :=
    (cfActualFactorSlots_filter31 T w).symm
  rw [cfActualArcIncomingColours31,cfOriginalS2OuterParentColouredWord31,List.filter_map,List.map_map,hw]
  change ((cfActualFactorSlots31 T).filter p).map c =
    (((cfActualFactorSlots31 T).filter m).filter p).map c
  rw [List.filter_filter]
  apply congrArg (List.map c)
  apply List.filter_congr
  intro i _
  simp [hh i,Bool.and_comm]

#print axioms cfOriginalS2OuterIncoming_insideFilter31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
