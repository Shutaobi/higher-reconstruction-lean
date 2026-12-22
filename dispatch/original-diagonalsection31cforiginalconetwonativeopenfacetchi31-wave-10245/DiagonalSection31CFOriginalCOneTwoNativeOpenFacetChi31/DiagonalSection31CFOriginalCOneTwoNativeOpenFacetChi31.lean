import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoGroundPairChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoTripleCollarChart31
import HigherReconstruction.DiagonalSection31CFOriginalCOneTwoOpenEllipseChi31
import Mathlib.Tactic.NormNum

/-! Attach the exact open-facet χ maps by restricting the original
all-subset inverse charts. Only the existing native closure is used.
The maps below hit precisely the open ground-pair facet and the open
chosen aerial--ground facet; the zero-height child endpoints are not
assigned a fictitious finite χ coordinate. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
/-- Literal cut of the ground-pair chart, with no endpoint included. -/
private def cf31COneTwoGroundOpenFacetChiTarget31 (χ : ℝ) :
    cf31COneTwoGroundPairChartTarget31 := by
  let y := cf31COneTwoGroundOpenEllipseChi31.symm χ
  refine ⟨(y.val.1,y.val.2,0),⟨y.property.1.le,le_refl _,by norm_num,?_⟩⟩
  have h : 1*y.val.1^2+2*y.val.2^2=1 := y.property.2
  simpa only [one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] using h

def cf31COneTwoGroundOpenFacetChiMap31 (χ : ℝ) :
    cf31ARRTWOpenEllipsoidClosure31 0 2 :=
  (cf31COneTwoGroundPairChartHomeomorph31.symm (cf31COneTwoGroundOpenFacetChiTarget31 χ)).val

theorem cf31COneTwoGroundOpenFacetChiMap_reads31 (χ : ℝ) :
    let w := cf31COneTwoGroundOpenFacetChiMap31 χ
    cf31COneTwoParentD31 w.val=0 ∧ 0 < cf31COneTwoParentH31 w.val ∧
    -cf31COneTwoParentX31 w.val/cf31COneTwoParentH31 w.val=χ := by
  intro w
  let y := cf31COneTwoGroundOpenEllipseChi31.symm χ
  have h : cf31COneTwoGroundPairParentRead31 w = (y.val.1,y.val.2,0) :=
    cf31COneTwoGroundPairChartHomeomorph_nativeRead31 (cf31COneTwoGroundOpenFacetChiTarget31 χ)
  have hx : cf31COneTwoParentX31 w.val = y.val.1 :=
    congrArg (fun z : CF31COneTwoGroundPairParentScalar31 => z.1) h
  have hy : cf31COneTwoParentH31 w.val = y.val.2 :=
    congrArg (fun z : CF31COneTwoGroundPairParentScalar31 => z.2.1) h
  have hd : cf31COneTwoParentD31 w.val = 0 :=
    congrArg (fun z : CF31COneTwoGroundPairParentScalar31 => z.2.2) h
  refine ⟨hd,?_,?_⟩
  · rw [hy]
    exact y.property.1
  · rw [hx,hy]
    exact (cf31COneTwoGroundOpenEllipseChi_symmRead31 χ).2

/-- Literal radius-zero cut on the selected three-label face. The
other native ground slot is left unchanged by the chart inverse. -/
private def cf31COneTwoTripleOpenFacetChiTarget31 (j : Fin 2) (χ : ℝ) :
    cf31COneTwoTripleChartTarget31 j := by
  let y := cf31COneTwoTripleOpenEllipseChi31.symm χ
  have hR : cf31COneTwoCollarRadicand31 0 y.val.1 y.val.2 = 3 := by
    norm_num [cf31COneTwoCollarRadicand31,cf31COneTwoRadialRadicand31]
  have hD : cf31COneTwoCollarD31 j 0 y.val.1 y.val.2 = cf31COneTwoTripleFaceGroundGap31 := by
    change cf31COneTwoRadialRoot31 (cf31COneTwoGroundSide31 j) (0*y.val.1) (0*y.val.2) =
      cf31COneTwoTripleFaceGroundGap31
    simp only [zero_mul]
    have e := cf31COneTwoInwardGroundGap_zero31 (cf31COneTwoGroundSide31 j) 0 0
    simpa only [cf31COneTwoInwardGroundGap31,cf31COneTwoInwardDelta31,
      cf31COneTwoInwardHeight31,zero_mul] using e
  refine ⟨(0,y.val),⟨⟨le_refl _,y.property.1.le,y.property.2⟩,⟨?_,?_⟩⟩⟩
  · change 0 < cf31COneTwoCollarRadicand31 0 y.val.1 y.val.2
    rw [hR]
    norm_num
  · change |(0:ℝ)*y.val.1| < cf31COneTwoCollarD31 j 0 y.val.1 y.val.2
    rw [zero_mul,abs_zero,hD]
    exact cf31COneTwoTripleFaceGroundGap_pos31

def cf31COneTwoTripleOpenFacetChiMap31 (j : Fin 2) (χ : ℝ) :
    cf31ARRTWOpenEllipsoidClosure31 0 2 :=
  ((cf31COneTwoTripleChart_homeomorph31 j).symm (cf31COneTwoTripleOpenFacetChiTarget31 j χ)).val

theorem cf31COneTwoTripleOpenFacetChiMap_reads31 (j : Fin 2) (χ : ℝ) :
    let w := cf31COneTwoTripleOpenFacetChiMap31 j χ
    let p := cf31COneTwoTripleDirection31 j w.val
    cf31COneTwoActualTripleScale31 j w.val=0 ∧ 0 < p.2 ∧ -p.1/p.2=χ := by
  intro w p
  let y := cf31COneTwoTripleOpenEllipseChi31.symm χ
  have h : cf31COneTwoNativeCollarRead31 j w = cf31COneTwoCollarValue31 j (0,y.val) :=
    cf31COneTwoTripleChart_homeomorph_rightRead31 j (cf31COneTwoTripleOpenFacetChiTarget31 j χ)
  have hp : p=y.val :=
    congrArg (fun z : CF31COneTwoCollarScalar31 => z.2.2.2.1) h
  have hr : cf31COneTwoActualTripleScale31 j w.val=0 :=
    congrArg (fun z : CF31COneTwoCollarScalar31 => z.2.2.2.2) h
  refine ⟨hr,?_,?_⟩
  · rw [hp]
    exact y.property.1
  · rw [hp]
    exact (cf31COneTwoTripleOpenEllipseChi_symmRead31 χ).2


/-- This is the entire original open ground-pair face, not just some
points in the collar. Whole-factor scalar injectivity is used only
in the already checked nontriple cap. -/
theorem cf31COneTwoGroundOpenFacetChiMap_surj31
    (w : cf31ARRTWOpenEllipsoidClosure31 0 2)
    (hD : cf31COneTwoParentD31 w.val=0) (hH : 0 < cf31COneTwoParentH31 w.val) :
    cf31COneTwoGroundOpenFacetChiMap31 (-cf31COneTwoParentX31 w.val/cf31COneTwoParentH31 w.val) = w := by
  let X := cf31COneTwoParentX31 w.val
  let H := cf31COneTwoParentH31 w.val
  have hm := (cf31COneTwoParent_spherical31 w.val w.property).2.2
  rw [hD] at hm
  have hMoment : 1*X^2+2*H^2=1 := by
    simpa only [one_mul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,add_zero] using hm
  let U : cf31COneTwoOpenEllipse31 1 := ⟨(X,H),hH,hMoment⟩
  let χ : ℝ := -X/H
  have hχ : cf31COneTwoGroundOpenEllipseChi31 U = χ := rfl
  have hy : cf31COneTwoGroundOpenEllipseChi31.symm χ = U := by
    rw [← hχ,Homeomorph.symm_apply_apply]
  let z := cf31COneTwoGroundOpenFacetChiMap31 χ
  obtain ⟨hd,_,_⟩ := cf31COneTwoGroundOpenFacetChiMap_reads31 χ
  change cf31COneTwoParentD31 z.val=0 at hd
  have e₀ : cf31COneTwoParentD31 z.val < 1/2 := by rw [hd]; norm_num
  have e₁ : cf31COneTwoParentD31 w.val < 1/2 := by rw [hD]; norm_num
  apply cf31COneTwoGroundPairChart_eqOfScalar31 z w e₀ e₁
  calc
    _ = ((cf31COneTwoGroundOpenEllipseChi31.symm χ).val.1,
      (cf31COneTwoGroundOpenEllipseChi31.symm χ).val.2,0) :=
      cf31COneTwoGroundPairChartHomeomorph_nativeRead31 (cf31COneTwoGroundOpenFacetChiTarget31 χ)
    _ = cf31COneTwoGroundPairParentRead31 w := by
      rw [hy]
      exact Prod.ext rfl (Prod.ext rfl hD.symm)

/-- All points of the original selected open face are read back with
the same child label. This already implies uniqueness on the facet
and does not require any claim about the opposite face. -/
theorem cf31COneTwoTripleOpenFacetChiMap_surj31 (j : Fin 2)
    (w : cf31COneTwoTripleChartSource31 j)
    (hr : cf31COneTwoActualTripleScale31 j w.val.val=0)
    (hv : 0 < (cf31COneTwoTripleDirection31 j w.val.val).2) :
    let p := cf31COneTwoTripleDirection31 j w.val.val
    cf31COneTwoTripleOpenFacetChiMap31 j (-p.1/p.2) = w.val := by
  intro p
  have hMoment : (2/3:ℝ)*p.1^2+2*p.2^2=1 :=
    cf31COneTwoTripleDirection_moment31 j w.val.val w.val.property
  let U : cf31COneTwoOpenEllipse31 (2/3) := ⟨p,hv,hMoment⟩
  let χ : ℝ := -p.1/p.2
  have hχ : cf31COneTwoTripleOpenEllipseChi31 U = χ := rfl
  have hU : cf31COneTwoTripleOpenEllipseChi31.symm χ = U := by
    rw [← hχ,Homeomorph.symm_apply_apply]
  have e : cf31COneTwoTripleOpenFacetChiTarget31 j χ =
      cf31COneTwoTripleChart_homeomorph31 j w := by
    apply Subtype.ext
    change ((0:ℝ),(cf31COneTwoTripleOpenEllipseChi31.symm χ).val) =
      (cf31COneTwoActualTripleScale31 j w.val.val,p)
    rw [hU,hr]
  change ((cf31COneTwoTripleChart_homeomorph31 j).symm
    (cf31COneTwoTripleOpenFacetChiTarget31 j χ)).val = w.val
  rw [e,Homeomorph.symm_apply_apply]

#print axioms cf31COneTwoGroundOpenFacetChiMap_reads31
#print axioms cf31COneTwoTripleOpenFacetChiMap_reads31
#print axioms cf31COneTwoGroundOpenFacetChiMap_surj31
#print axioms cf31COneTwoTripleOpenFacetChiMap_surj31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
