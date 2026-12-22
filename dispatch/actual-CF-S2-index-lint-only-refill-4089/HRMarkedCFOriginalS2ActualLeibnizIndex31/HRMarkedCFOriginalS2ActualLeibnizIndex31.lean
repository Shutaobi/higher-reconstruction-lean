import HigherReconstruction.HRMarkedCFOriginalS2LeibnizFibre31
import HigherReconstruction.HRMarkedCFRealFaceFactorAxes31

/-! Actual outside slots of the selected clean graph. A full target
lift is precisely the product of its actual contraction fibres;
refilling these choices recovers the exact original parent arc.
The literal outside contraction is injective by Clean. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1500000

abbrev CFOriginalS2OutsideAxis31 := (cfActualOutsideFactor31 F L h).factor.Axis

def cfOriginalS2OutsidePair31 (i : CFOriginalS2OutsideAxis31 F L h) :=
  L.outerArc ((cfActualOutsideFactor31 F L h).factor.edge i)

theorem cfOriginalS2OutsidePair_injective31 :
    Function.Injective (cfOriginalS2OutsidePair31 F L h) := by
  intro i j he
  have e₁ := cfRealFactorAxis_outer31 F L h i
  have e₂ := cfRealFactorAxis_outer31 F L h j
  have e := h.2.2 ((cfRealActualAxes31 F L h) (.inr i)) ((cfRealActualAxes31 F L h) (.inr j))
    ⟨cfRealActualAxis_outside31 F L h i,cfRealActualAxis_outside31 F L h j,e₁.trans (he.trans e₂.symm)⟩
  exact Sum.inr.inj ((cfRealActualAxes31 F L h).injective e)

def cfOriginalS2ActualOutsideLifts31 (i : CFOriginalS2OutsideAxis31 F L h) :
    {v : Vertex b m // cfOriginalS2CollapseTarget31 F v = (cfOriginalS2OutsidePair31 F L h i).2} :=
  ⟨((cfRealActualAxes31 F L h) (.inr i)).val.2,
    congrArg (fun p : Fin (b+1) × Option (Vertex b m) => p.2)
      (cfRealFactorAxis_outer31 F L h i)⟩

def cfOriginalS2ActualLeibnizIndex31 :
    ((i : CFOriginalS2OutsideAxis31 F L h) →
      {v : Vertex b m // cfOriginalS2CollapseTarget31 F v = (cfOriginalS2OutsidePair31 F L h i).2}) ≃
    ((i : CFOriginalS2OutsideAxis31 F L h) →
      CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :=
  Equiv.piCongrRight fun i => cfOriginalS2LeibnizTarget_equiv31 F (cfOriginalS2OutsidePair31 F L h i).2

def cfOriginalS2RefillOutsideArc31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) : Arc b m :=
  ((cfOriginalS2OutsidePair31 F L h i).1,
    ((cfOriginalS2LeibnizTarget_equiv31 F (cfOriginalS2OutsidePair31 F L h i).2).symm u).val)

theorem cfOriginalS2RefillOutsideArc_contract31 (i : CFOriginalS2OutsideAxis31 F L h)
    (u : CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    cfOriginalS2CollapseArc31 F (cfOriginalS2RefillOutsideArc31 F L h i u) =
      cfOriginalS2OutsidePair31 F L h i :=
  Prod.ext rfl (((cfOriginalS2LeibnizTarget_equiv31 F (cfOriginalS2OutsidePair31 F L h i).2).symm u).property)

theorem cfOriginalS2RefillOutsideArc_actual31 (i : CFOriginalS2OutsideAxis31 F L h) :
    cfOriginalS2RefillOutsideArc31 F L h i
      ((cfOriginalS2ActualLeibnizIndex31 F L h) (cfOriginalS2ActualOutsideLifts31 F L h) i) =
      ((cfRealActualAxes31 F L h) (.inr i)).val := by
  apply Prod.ext
  · exact congrArg (fun p : Fin (b+1) × Option (Vertex b m) => p.1) (cfRealFactorAxis_outer31 F L h i).symm
  · change ((cfOriginalS2LeibnizTarget_equiv31 F _).symm
        ((cfOriginalS2LeibnizTarget_equiv31 F _) (cfOriginalS2ActualOutsideLifts31 F L h i))).val = _
    rw [Equiv.symm_apply_apply]
    rfl

theorem cfOriginalS2RefillOutsideArc_simple31
    (u : ∀ i : CFOriginalS2OutsideAxis31 F L h, CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2) :
    Function.Injective (fun i => cfOriginalS2RefillOutsideArc31 F L h i (u i)) := by
  intro i j he
  apply cfOriginalS2OutsidePair_injective31 F L h
  have he' := congrArg (cfOriginalS2CollapseArc31 F) he
  rw [cfOriginalS2RefillOutsideArc_contract31,cfOriginalS2RefillOutsideArc_contract31] at he'
  exact he'

#print axioms cfOriginalS2OutsidePair_injective31
#print axioms cfOriginalS2RefillOutsideArc_contract31
#print axioms cfOriginalS2RefillOutsideArc_actual31
#print axioms cfOriginalS2RefillOutsideArc_simple31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
