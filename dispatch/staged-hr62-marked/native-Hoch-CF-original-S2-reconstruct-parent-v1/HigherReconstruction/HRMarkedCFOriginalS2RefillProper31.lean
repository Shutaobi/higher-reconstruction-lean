import HigherReconstruction.HRMarkedCFOriginalS2ActualLeibnizIndex31

/-! Every allowed outside target reattachment preserves the actual
contracted source/target pair. It cannot create an outside loop, since
the unchanged surviving target was already proper in the original graph
and any reattached target is in the disjoint inner cluster. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1450000

theorem cfOriginalS2RefillOutsideArc_sameContract31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    cfOriginalS2CollapseArc31 F (cfOriginalS2RefillOutsideArc31 F L h i u) =
      cfOriginalS2CollapseArc31 F ((cfRealActualAxes31 F L h) (.inr i)).val :=
  (cfOriginalS2RefillOutsideArc_contract31 F L h i u).trans
    ((cfRealFactorAxis_outer31 F L h i).symm.trans
      (cfOriginalS2CollapseArc_onOriginal31 F ((cfRealActualAxes31 F L h) (.inr i))).symm)

theorem cfOriginalS2RefillOutsideArc_source31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    (cfOriginalS2RefillOutsideArc31 F L h i u).1 =
      ((cfRealActualAxes31 F L h) (.inr i)).val.1 :=
  congrArg (fun a : Fin (b+1) × Option (Vertex b m) => a.1)
    (cfOriginalS2RefillOutsideArc_sameContract31 F L h i u)

theorem cfOriginalS2RefillOutsideArc_outside31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    (cfOriginalS2RefillOutsideArc31 F L h i u).1 ∉ F.aerials := by
  rw [cfOriginalS2RefillOutsideArc_source31 F L h i u]
  exact cfRealActualAxis_outside31 F L h i

theorem cfOriginalS2RefillOutsideArc_proper31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    (cfOriginalS2RefillOutsideArc31 F L h i u).2 ≠
      .inl (cfOriginalS2RefillOutsideArc31 F L h i u).1 := by
  let e := (cfRealActualAxes31 F L h) (.inr i)
  let a := cfOriginalS2RefillOutsideArc31 F L h i u
  intro ha
  change a.2 = .inl a.1 at ha
  have hn : ¬inside F.aerials F.grounds (.inl a.1) :=
    cfOriginalS2RefillOutsideArc_outside31 F L h i u
  have hs : cfOriginalS2CollapseTarget31 F a.2 = cfOriginalS2CollapseTarget31 F e.val.2 :=
    congrArg (fun q : Fin (b+1) × Option (Vertex b m) => q.2)
      (cfOriginalS2RefillOutsideArc_sameContract31 F L h i u)
  have hr : cfOriginalS2CollapseTarget31 F a.2 = some (.inl a.1) :=
    (cfOriginalS2CollapseTarget_some31 F a.2 (.inl a.1)).mpr ⟨ha,hn⟩
  have he := (cfOriginalS2CollapseTarget_some31 F e.val.2 (.inl a.1)).mp (hs.symm.trans hr)
  exact G.proper e.val e.property (he.1.trans (congrArg Sum.inl
    (cfOriginalS2RefillOutsideArc_source31 F L h i u)))

#print axioms cfOriginalS2RefillOutsideArc_sameContract31
#print axioms cfOriginalS2RefillOutsideArc_source31
#print axioms cfOriginalS2RefillOutsideArc_outside31
#print axioms cfOriginalS2RefillOutsideArc_proper31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
