import HigherReconstruction.HRMarkedCFOriginalS2OuterIncomingMarked31
import HigherReconstruction.HRMarkedCFOriginalS2MarkedColourIndex31
import HigherReconstruction.HRMarkedCFActualRefillTargetListFilter31

/-! The old inside vertex receives the original marked outside list
filtered by the actual reattached endpoint. This is proved equal to
the exact signed Leibniz path's incoming colour sequence at that same
cluster index, rather than a matching cardinality. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open Motion.Stokes.Configuration.Cross.Matrix Motion.Stokes.Configuration.OrderingSign
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
variable {I : Type} (c : CFOriginalS2OutsideAxis31 F L h → Option I)
set_option maxHeartbeats 1800000

theorem cfOriginalS2OuterIncoming_exactPath31 (u : CFOriginalS2RefillSelection31 F L h)
    (i : Fin (F.aerials.card+F.grounds.card)) :
    let rs := cfOriginalS2OutsideMarkColours31 F L h c
    let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h c).symm u
    let v := (cfOriginalS2ClusterFin31 F L) i
    cfActualArcIncomingColours31 (cfOriginalS2OuterParentColouredWord31 F L h u c) v.val =
      cfActualRefillTargetColours31 rs p i := by
  let rs := cfOriginalS2OutsideMarkColours31 F L h c
  let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h c).symm u
  let v := (cfOriginalS2ClusterFin31 F L) i
  let e := cfOriginalS2OutsideColourSlotsEquiv31 F L h c
  let q : CFOriginalS2OutsideAxis31 F L h → Bool := fun a =>
    decide ((cfOriginalS2RefillOutsideArc31 F L h a (u a)).2 = v.val)
  change cfActualArcIncomingColours31 (cfOriginalS2OuterParentColouredWord31 F L h u c) v.val =
      cfActualRefillTargetColours31 rs p i
  rw [cfOriginalS2OuterIncoming_insideFilter31 F L h u c v,
    cfOriginalS2OutsideMarkSlots_ofFn31 F L h c,cfActualRefillTargetColours_filter31]
  change ((List.ofFn (fun j => (e j).val)).filter q).map c =
    ((List.ofFn (fun j => (p j,rs.get j))).filter (fun a => i=a.1)).map Prod.snd
  apply cfActualListOfFn_filterRead31
  · intro j
    have hd := cfOriginalS2ReattachedChoice_target31 F L h c u j
    change (cfOriginalS2RefillOutsideArc31 F L h (e j).val (u (e j).val)).2 =
      ((cfOriginalS2ClusterFin31 F L) (p j)).val at hd
    have he : (cfOriginalS2RefillOutsideArc31 F L h (e j).val (u (e j).val)).2 = v.val ↔ i=p j := by
      rw [hd]
      exact ⟨fun t => ((cfOriginalS2ClusterFin31 F L).injective (Subtype.ext t)).symm,
        fun t => congrArg (fun u => ((cfOriginalS2ClusterFin31 F L) u).val) t.symm⟩
    exact cfActualParentDecideIff31 he
  · intro j
    exact (cfOriginalS2OutsideMarkColours_get31 F L h c j).symm

#print axioms cfOriginalS2OuterIncoming_exactPath31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
