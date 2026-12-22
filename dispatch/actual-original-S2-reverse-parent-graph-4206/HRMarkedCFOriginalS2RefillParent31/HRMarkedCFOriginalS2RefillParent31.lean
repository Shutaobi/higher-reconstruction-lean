import HigherReconstruction.HRMarkedCFOriginalS2RefillProper31

/-! Reassemble the genuine parent codimension-one graph for every allowed
outside reattachment. Original inside arcs are kept; outside arcs stay
simple and proper. The original reattachment returns the literal
starting graph, not just another graph with the same edge count. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration
open scoped Classical
variable {b m : ℕ} {G : Codim b m} (F : RealFace G) (L : F.Labels) (h : F.Clean)
set_option maxHeartbeats 1450000

abbrev CFOriginalS2RefillSelection31 := (i : CFOriginalS2OutsideAxis31 F L h) →
  CFOriginalS2LeibnizTarget31 F (cfOriginalS2OutsidePair31 F L h i).2

def cfOriginalS2RefillAllArc31 (u : CFOriginalS2RefillSelection31 F L h) :
    CFRealActualAxes31 F L h → Arc b m
  | .inl i => ((cfRealActualAxes31 F L h) (.inl i)).val
  | .inr i => cfOriginalS2RefillOutsideArc31 F L h i (u i)

theorem cfOriginalS2RefillAllArc_injective31 (u : CFOriginalS2RefillSelection31 F L h) :
    Function.Injective (cfOriginalS2RefillAllArc31 F L h u) := by
  intro i j he
  cases i with
  | inl i =>
    cases j with
    | inl j => exact (cfRealActualAxes31 F L h).injective (Subtype.ext he)
    | inr j =>
      have hi := (cfRealActualAxis_inside31 F L h i).1
      have hf : ((cfRealActualAxes31 F L h) (.inl i)).val.1 =
          (cfOriginalS2RefillOutsideArc31 F L h j (u j)).1 := congrArg (fun a : Arc b m => a.1) he
      exact (cfOriginalS2RefillOutsideArc_outside31 F L h j (u j) (hf ▸ hi)).elim
  | inr i =>
    cases j with
    | inl j =>
      have hj := (cfRealActualAxis_inside31 F L h j).1
      have hf : ((cfRealActualAxes31 F L h) (.inl j)).val.1 =
          (cfOriginalS2RefillOutsideArc31 F L h i (u i)).1 := congrArg (fun a : Arc b m => a.1) he.symm
      exact (cfOriginalS2RefillOutsideArc_outside31 F L h i (u i) (hf ▸ hj)).elim
    | inr j =>
      exact congrArg Sum.inr (cfOriginalS2RefillOutsideArc_simple31 F L h u he)

def cfOriginalS2RefilledCodim31 (u : CFOriginalS2RefillSelection31 F L h) : Codim b m where
  arcs := Finset.univ.image (cfOriginalS2RefillAllArc31 F L h u)
  dimension_pos := G.dimension_pos
  card := by
    rw [Finset.card_image_of_injective _ (cfOriginalS2RefillAllArc_injective31 F L h u),
      Finset.card_univ,Fintype.card_congr (cfRealActualAxes31 F L h),Fintype.card_coe]
    exact G.card
  proper := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    cases j with
    | inl i => exact G.proper _ ((cfRealActualAxes31 F L h) (.inl i)).property
    | inr i => exact cfOriginalS2RefillOutsideArc_proper31 F L h i (u i)

def cfOriginalS2ActualRefillSelection31 : CFOriginalS2RefillSelection31 F L h :=
  (cfOriginalS2ActualLeibnizIndex31 F L h) (cfOriginalS2ActualOutsideLifts31 F L h)

theorem cfOriginalS2RefillAllArc_original31 (i : CFRealActualAxes31 F L h) :
    cfOriginalS2RefillAllArc31 F L h (cfOriginalS2ActualRefillSelection31 F L h) i =
      ((cfRealActualAxes31 F L h) i).val := by
  cases i with
  | inl i => rfl
  | inr i => exact cfOriginalS2RefillOutsideArc_actual31 F L h i

private theorem cfCodim_eq_of_arcs31 {X Y : Codim b m} (h : X.arcs = Y.arcs) : X=Y := by
  cases X
  cases Y
  cases h
  rfl

theorem cfOriginalS2RefilledCodim_original31 :
    cfOriginalS2RefilledCodim31 F L h (cfOriginalS2ActualRefillSelection31 F L h) = G := by
  apply cfCodim_eq_of_arcs31
  ext a
  change a ∈ Finset.univ.image
      (cfOriginalS2RefillAllArc31 F L h (cfOriginalS2ActualRefillSelection31 F L h)) ↔ a ∈ G.arcs
  constructor
  · intro ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    rw [cfOriginalS2RefillAllArc_original31]
    exact ((cfRealActualAxes31 F L h) j).property
  · intro ha
    let v : ↥G.arcs := ⟨a,ha⟩
    refine Finset.mem_image.mpr ⟨(cfRealActualAxes31 F L h).symm v,Finset.mem_univ _,?_⟩
    rw [cfOriginalS2RefillAllArc_original31,Equiv.apply_symm_apply]
    rfl

#print axioms cfOriginalS2RefillAllArc_injective31
#print axioms cfOriginalS2RefilledCodim31
#print axioms cfOriginalS2RefillAllArc_original31
#print axioms cfOriginalS2RefilledCodim_original31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
