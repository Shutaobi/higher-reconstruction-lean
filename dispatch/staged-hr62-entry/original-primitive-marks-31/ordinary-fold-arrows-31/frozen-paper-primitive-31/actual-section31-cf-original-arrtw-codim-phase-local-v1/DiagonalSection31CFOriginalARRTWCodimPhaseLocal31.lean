import HigherReconstruction.DiagonalSection31CFOriginalARRTWCodimPhase31
import HigherReconstruction.DiagonalSection31CFOriginalARRTWEdgePhaseRegularity31

/-! The same actual A.5 phases on one closed relative chart, with
higher derivatives of their ambient representatives. At each original
Codim arc the two labelled pair factors are read from the same κ.
The order parameter is used at 2 for the local Stokes primitive;
neither chart nor extension of arbitrary topological coordinates is
assumed to be smooth. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open FaceCensus

variable {b n : ℕ} {G : Codim b n}

theorem cf31ARRTWOriginalCodimPhase_local31 {k : WithTop ℕ∞}
    (O E : Set (Chart ℝ b n))
    (κ : E → (S : CF31ARRTWRetainedSubset31 b n) → CF31ARRTWEllipsoid (↥S.val))
    (a : (S : CF31ARRTWRetainedSubset31 b n) → ↥S.val → Chart ℝ b n → ℝ × ℝ)
    (ha : ∀ S i, ContDiffOn ℝ k (a S i) O)
    (hr : ∀ (y : E) S i, a S i y.val = (κ y S).val i) :
    ∃ Θ : ↥G.arcs → Chart ℝ b n → ℝ × ℝ,
      ∀ e, ContDiffOn ℝ k (Θ e) O ∧
        ∀ y : E, Θ e y.val = cf31ARRTWOriginalCodimPhase31 e (κ y) ∧
          radius (Θ e y.val) = 1 := by
  let W (p : CFDoubleOpenPair31 b n) : Bool → Chart ℝ b n → ℝ × ℝ := fun r =>
    if r then a (cf31ARRTWPairSubset31 p) (cf31ARRTWPairSecond31 p)
    else a (cf31ARRTWPairSubset31 p) (cf31ARRTWPairFirst31 p)
  have hW (p : CFDoubleOpenPair31 b n) (r : Bool) : ContDiffOn ℝ k (W p r) O := by
    cases r
    · exact ha (cf31ARRTWPairSubset31 p) (cf31ARRTWPairFirst31 p)
    · exact ha (cf31ARRTWPairSubset31 p) (cf31ARRTWPairSecond31 p)
  have hRead (p : CFDoubleOpenPair31 b n) (r : Bool) (y : E) :
      W p r y.val = cf31ARRTWA8PairFactor31 p r (κ y) := by
    cases r
    · exact hr y (cf31ARRTWPairSubset31 p) (cf31ARRTWPairFirst31 p)
    · exact hr y (cf31ARRTWPairSubset31 p) (cf31ARRTWPairSecond31 p)
  let Θ (e : ↥G.arcs) (y : Chart ℝ b n) :=
    cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (W (cf31A5CodimDirectPair31 e)) y)
      (bar (cf31ARRTWA8PairAmbientDirection31 (W (cf31A5CodimReflectedPair31 e)) y))
  refine ⟨Θ,?_⟩
  intro e
  let d := cf31A5CodimDirectPair31 e
  let r := cf31A5CodimReflectedPair31 e
  refine ⟨cf31ARRTWOriginalEdgePhase_contDiffOn31 O (W d) (W r) (hW d) (hW r),?_⟩
  intro y
  have hf : Θ e y.val = cf31ARRTWOriginalCodimPhase31 e (κ y) := by
    change cf31PhaseMul (cf31ARRTWA8PairAmbientDirection31 (W d) y.val)
      (bar (cf31ARRTWA8PairAmbientDirection31 (W r) y.val)) = _
    rw [cf31ARRTWA8PairAmbientDirection_openRead31 d (W d) y.val (κ y) (fun u => hRead d u y),
      cf31ARRTWA8PairAmbientDirection_openRead31 r (W r) y.val (κ y) (fun u => hRead r u y)]
    rfl
  have hd : radius (cf31ARRTWPairDirection31 d (κ y (cf31ARRTWPairSubset31 d))) = 1 := by
    rw [cf31ARRTWPairDirection_unit31]
    apply cf31UnitPhase_radius
    rw [cf31ARRTWPairGap_radius31]
    norm_num
  have hr' : radius (cf31ARRTWPairDirection31 r (κ y (cf31ARRTWPairSubset31 r))) = 1 := by
    rw [cf31ARRTWPairDirection_unit31]
    apply cf31UnitPhase_radius
    rw [cf31ARRTWPairGap_radius31]
    norm_num
  refine ⟨hf,?_⟩
  rw [hf]
  let D := cf31ARRTWPairDirection31 d (κ y (cf31ARRTWPairSubset31 d))
  let R := cf31ARRTWPairDirection31 r (κ y (cf31ARRTWPairSubset31 r))
  change radius (cf31PhaseMul D (bar R)) = 1
  have h : radius (cf31PhaseMul D (bar R)) = radius D * radius R := by
    change (D.1*R.1-D.2*(-R.2))*(D.1*R.1-D.2*(-R.2)) +
      (D.2*R.1+D.1*(-R.2))*(D.2*R.1+D.1*(-R.2)) =
        (D.1*D.1+D.2*D.2)*(R.1*R.1+R.2*R.2)
    ring
  exact h.trans (by rw [show radius D = 1 from hd,show radius R = 1 from hr',one_mul])

#print axioms cf31ARRTWOriginalCodimPhase_local31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
