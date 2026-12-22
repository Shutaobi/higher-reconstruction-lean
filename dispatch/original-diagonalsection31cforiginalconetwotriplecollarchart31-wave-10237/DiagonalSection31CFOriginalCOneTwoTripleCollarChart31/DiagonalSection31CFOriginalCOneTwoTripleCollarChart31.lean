import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarBothReads31

/-! The continuous inverse of the same compact chamber chart. The
opposite retained factor has its genuine nonvanishing scale; this
proves continuity of the actual chart inverse, not another carrier. -/
noncomputable section
open Topology
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

theorem cf31COneTwoAllCollarPredict_onTargetContinuous31 (j : Fin 2) :
    Continuous (fun p : cf31COneTwoTripleChartTarget31 j => cf31COneTwoAllCollarPredict31 j p.val) := by
  let C := cf31COneTwoTripleChartTarget31 j
  let h (p : C) := cf31COneTwoCollarValue31 j p.val
  have hc : Continuous h := (cf31COneTwoCollarValue_continuous31 j).comp continuous_subtype_val
  have hr : Continuous (fun p : C => p.val.1) := continuous_fst.comp continuous_subtype_val
  have hu : Continuous (fun p : C => p.val.2.1) := continuous_snd.fst.comp continuous_subtype_val
  have hd : Continuous (fun p : C => cf31COneTwoCollarOppositeDelta31 j p.val) :=
    (hr.mul hu).add (continuous_const.mul hc.snd.snd.fst)
  have hR : Continuous (fun p : C => cf31COneTwoCollarOppositeScale31 j p.val) :=
    Real.continuous_sqrt.comp ((continuous_const.mul (hd.pow 2)).add
      (continuous_const.mul (hc.snd.fst.pow 2)))
  have hpos (p : C) : cf31COneTwoCollarOppositeScale31 j p.val ≠ 0 :=
    (cf31COneTwoCollarOppositeScale_pos31 j p.val p.property.2).ne'
  have he := hd.div hR hpos
  have hh := hc.snd.fst.div hR hpos
  apply continuous_pi
  intro k
  by_cases ek : k = j
  · simpa only [cf31COneTwoAllCollarPredict31,if_pos ek] using hc
  · simpa only [cf31COneTwoAllCollarPredict31,if_neg ek] using
      (hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.fst.prodMk ((he.prodMk hh).prodMk hR))))

private theorem cf31COneTwoTripleChart_surjRead31 (j : Fin 2)
    (p : cf31COneTwoTripleChartTarget31 j) :
    ∃ w : cf31COneTwoTripleChartSource31 j,
      cf31COneTwoNativeCollarRead31 j w.val = cf31COneTwoCollarValue31 j p.val := by
  let r := p.val.1
  let u := p.val.2.1
  let v := p.val.2.2
  have hp : p.val ∈ cf31COneTwoCollarParameterOpen31 j := p.property.2
  obtain ⟨hr,hv,hM⟩ := p.property.1
  have hd : 0 < cf31COneTwoCollarD31 j r u v := lt_of_le_of_lt (abs_nonneg _) hp.2
  obtain ⟨w,ew⟩ := cf31COneTwoCollarValue_memRange31 j r u v hr hv hM hp.1 hd
  have ep : cf31COneTwoCollarValue31 j (r,(u,v)) = cf31COneTwoCollarValue31 j p.val := rfl
  have ew' := ew.trans ep
  have hw : w ∈ cf31COneTwoTripleChartSource31 j := by
    change cf31COneTwoNativeCollarRead31 j w ∈ cf31COneTwoCollarScalarOpen31 j
    rw [ew']
    exact cf31COneTwoCollarValue_memScalarOpen31 j p.val hp
  exact ⟨⟨w,hw⟩,ew'⟩

private def cf31COneTwoTripleChart_to31 (j : Fin 2) (w : cf31COneTwoTripleChartSource31 j) :
    cf31COneTwoTripleChartTarget31 j :=
  ⟨cf31COneTwoTripleChartRead31 j w.val,(cf31COneTwoTripleChart_nativeRead31 j w.val w.property).1⟩

private def cf31COneTwoTripleChart_from31 (j : Fin 2) (p : cf31COneTwoTripleChartTarget31 j) :
    cf31COneTwoTripleChartSource31 j :=
  (cf31COneTwoTripleChart_surjRead31 j p).choose

private theorem cf31COneTwoTripleChart_fromRead31 (j : Fin 2) (p : cf31COneTwoTripleChartTarget31 j) :
    cf31COneTwoNativeCollarRead31 j (cf31COneTwoTripleChart_from31 j p).val =
      cf31COneTwoCollarValue31 j p.val :=
  (cf31COneTwoTripleChart_surjRead31 j p).choose_spec

def cf31COneTwoTripleChart_homeomorph31 (j : Fin 2) :
    (cf31COneTwoTripleChartSource31 j) ≃ₜ (cf31COneTwoTripleChartTarget31 j) where
  toFun := cf31COneTwoTripleChart_to31 j
  invFun := cf31COneTwoTripleChart_from31 j
  left_inv w := by
    let p := cf31COneTwoTripleChart_to31 j w
    apply Subtype.ext
    apply (cf31COneTwoBothCollarReads_embedding31.isEmbedding.injective)
    have e₁ := cf31COneTwoAllCollarPredict_read31 j p.val p.property.2 _
      (cf31COneTwoTripleChart_fromRead31 j p)
    have e₂ := cf31COneTwoAllCollarPredict_read31 j p.val p.property.2 w.val
      (cf31COneTwoTripleChart_nativeRead31 j w.val w.property).2
    exact e₁.trans e₂.symm
  right_inv p := by
    apply Subtype.ext
    change cf31COneTwoTripleChartRead31 j (cf31COneTwoTripleChart_from31 j p).val = p.val
    exact congrArg (fun t : CF31COneTwoCollarScalar31 => (t.2.2.2.2,t.2.2.2.1))
      (cf31COneTwoTripleChart_fromRead31 j p)
  continuous_toFun :=
    ((cf31COneTwoTripleChartRead_continuous31 j).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk _ _
    apply cf31COneTwoBothCollarReads_embedding31.isEmbedding.continuous_iff.mpr
    have he : (fun p : cf31COneTwoTripleChartTarget31 j =>
        cf31COneTwoBothCollarReads31 (cf31COneTwoTripleChart_from31 j p).val) =
        fun p => cf31COneTwoAllCollarPredict31 j p.val := by
      funext p
      exact cf31COneTwoAllCollarPredict_read31 j p.val p.property.2 _
        (cf31COneTwoTripleChart_fromRead31 j p)
    change Continuous (fun p : cf31COneTwoTripleChartTarget31 j =>
      cf31COneTwoBothCollarReads31 (cf31COneTwoTripleChart_from31 j p).val)
    rw [he]
    exact cf31COneTwoAllCollarPredict_onTargetContinuous31 j

theorem cf31COneTwoTripleChart_homeomorph_rightRead31 (j : Fin 2)
    (p : cf31COneTwoTripleChartTarget31 j) :
    cf31COneTwoNativeCollarRead31 j ((cf31COneTwoTripleChart_homeomorph31 j).symm p).val =
      cf31COneTwoCollarValue31 j p.val :=
  cf31COneTwoTripleChart_fromRead31 j p

#print axioms cf31COneTwoAllCollarPredict_onTargetContinuous31
#print axioms cf31COneTwoTripleChart_homeomorph31
#print axioms cf31COneTwoTripleChart_homeomorph_rightRead31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
