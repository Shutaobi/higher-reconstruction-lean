import HigherReconstruction.HRMarkedCFOriginalS2ColourChoiceSum31
import HigherReconstruction.HRMarkedCFOriginalS2RefilledArcs31

/-! The target in each Leibniz path is the literal endpoint of the
corresponding arrow in the actual reattached parent. No arbitrary
bijection between equal-size label sets is used here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1400000

theorem cfOriginalS2LeibnizTarget_none_value31 {t : Option (Vertex b m)}
    (ht : t=none) (v : CFOriginalS2LeibnizTarget31 F t) :
    let z : {v : Vertex b m // inside F.aerials F.grounds v} :=
      cast (congrArg (CFOriginalS2LeibnizTarget31 F) ht) v
    ((cfOriginalS2LeibnizTarget_equiv31 F t).symm v).val = z.val := by
  cases ht
  rfl

theorem cfOriginalS2MarkedFibre_actualTarget31 (i : CFOriginalS2OutsideMarkedAxis31 F L h)
    (v : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i.val).2) :
    (cfOriginalS2RefillOutsideArc31 F L h i.val v).2 =
      ((cfOriginalS2ClusterFin31 F L) ((cfOriginalS2MarkedFibre_equiv31 F L h i) v)).val := by
  let z : {v : Vertex b m // inside F.aerials F.grounds v} :=
    cast (congrArg (CFOriginalS2LeibnizTarget31 F) i.property) v
  have hZ : ((cfOriginalS2ClusterFin31 F L) ((cfOriginalS2MarkedFibre_equiv31 F L h i) v)).val =
      z.val := by
    change ((cfOriginalS2ClusterFin31 F L) ((cfOriginalS2ClusterFin31 F L).symm z)).val = z.val
    rw [Equiv.apply_symm_apply]
  rw [hZ]
  exact cfOriginalS2LeibnizTarget_none_value31 F i.property v

theorem cfOriginalS2ReattachedMarkedPath_target31 {I : Type}
    (c : CFOriginalS2OutsideAxis31 F L h → Option I)
    (p : Fin (cfOriginalS2OutsideMarkColours31 F L h c).length → Fin (F.aerials.card+F.grounds.card))
    (i : CFOriginalS2OutsideMarkedAxis31 F L h) :
    let u := (cfOriginalS2OutsideColourChoicesEquiv31 F L h c) p
    (((cfOriginalS2RefilledAxisEquiv31 F L h u) (.inr i.val)).val).2 =
      ((cfOriginalS2ClusterFin31 F L)
        (p ((cfOriginalS2OutsideColourSlotsEquiv31 F L h c).symm i))).val := by
  let u := (cfOriginalS2OutsideColourChoicesEquiv31 F L h c) p
  change (cfOriginalS2RefillOutsideArc31 F L h i.val (u i.val)).2 = _
  rw [cfOriginalS2MarkedFibre_actualTarget31 F L h i]
  exact congrArg (fun j => ((cfOriginalS2ClusterFin31 F L) j).val)
    (cfOriginalS2OutsideColourChoices_marked31 F L h c p i)

theorem cfOriginalS2ReattachedChoice_target31 {I : Type}
    (c : CFOriginalS2OutsideAxis31 F L h → Option I)
    (u : CFOriginalS2RefillSelection31 F L h)
    (j : Fin (cfOriginalS2OutsideMarkColours31 F L h c).length) :
    let i := (cfOriginalS2OutsideColourSlotsEquiv31 F L h c) j
    let p := (cfOriginalS2OutsideColourChoicesEquiv31 F L h c).symm u
    (((cfOriginalS2RefilledAxisEquiv31 F L h u) (.inr i.val)).val).2 =
      ((cfOriginalS2ClusterFin31 F L) (p j)).val := by
  let i := (cfOriginalS2OutsideColourSlotsEquiv31 F L h c) j
  let e := cfOriginalS2OutsideColourChoicesEquiv31 F L h c
  have ht := cfOriginalS2ReattachedMarkedPath_target31 F L h c (e.symm u) i
  change (((cfOriginalS2RefilledAxisEquiv31 F L h (e (e.symm u))) (.inr i.val)).val).2 =
      ((cfOriginalS2ClusterFin31 F L) ((e.symm u) ((cfOriginalS2OutsideColourSlotsEquiv31 F L h c).symm
        ((cfOriginalS2OutsideColourSlotsEquiv31 F L h c) j)))).val at ht
  rw [e.apply_symm_apply,Equiv.symm_apply_apply] at ht
  exact ht

#print axioms cfOriginalS2LeibnizTarget_none_value31
#print axioms cfOriginalS2MarkedFibre_actualTarget31
#print axioms cfOriginalS2ReattachedMarkedPath_target31
#print axioms cfOriginalS2ReattachedChoice_target31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
