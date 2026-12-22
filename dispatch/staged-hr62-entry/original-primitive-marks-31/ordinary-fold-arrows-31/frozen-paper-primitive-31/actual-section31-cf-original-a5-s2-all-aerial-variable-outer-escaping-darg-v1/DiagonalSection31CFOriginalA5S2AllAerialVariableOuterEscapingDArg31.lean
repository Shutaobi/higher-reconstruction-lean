import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingGapFDeriv31
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two genuine gaps at an original ground target are conjugates.
Their phase is consequently the indicated rational unit phase on the
same signed coordinates. At the zero face, the direct-minus-reflected
dArg expression uses the genuine gap jets, and sees no tangential
change of either the outer sites or the inner point. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration

private theorem cf31GroundConjugatePair_phase31 (a b : ℝ)
    (h : 0 < a*a+b*b) :
    cf31PhaseMul (cf31UnitPhase (a,b)) (bar (cf31UnitPhase (a,-b))) =
      ((a*a-b*b)/(a*a+b*b),(2*a*b)/(a*a+b*b)) := by
  let d : ℝ := a*a+b*b
  let s : ℝ := Real.sqrt d
  have hR : radius ((a,-b) : ℝ × ℝ) = d := by
    change a*a + (-b)*(-b) = a*a+b*b
    rw [neg_mul_neg]
  have hS : s ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  have hs : s*s = d := by
    simpa only [pow_two] using Real.sq_sqrt h.le
  unfold cf31UnitPhase
  rw [hR]
  apply Prod.ext
  · change (a/s)*(a/s) - (b/s)*(-((-b)/s)) = (a*a-b*b)/d
    rw [← hs]
    field_simp [hS] <;> ring
  · change (b/s)*(a/s) + (a/s)*(-((-b)/s)) = (2*a*b)/d
    rw [← hs]
    field_simp [hS] <;> ring

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalVariableOuterEscapingPhase_rationalRead31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (z : CF31A5VariableOuterAmbient31 F) :
    let A := cf31A5OriginalVariableOuterSignedGap31 F ha hAll false e.val.1 j z
    0 < radius A →
    cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll z.1 e z.2 =
      ((A.1*A.1-A.2*A.2)/radius A,(2*A.1*A.2)/radius A) := by
  intro A h
  have er : cf31A5OriginalVariableOuterSignedGap31 F ha hAll true e.val.1 j z = (A.1,-A.2) := by
    apply Prod.ext
    · rfl
    · rfl
  unfold cf31A5OriginalVariableOuterEscapingPhase31
  rw [cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he z,
    cf31A5OriginalVariableOuterReflectedGap_read31 F ha hAll e j he z,er]
  exact cf31GroundConjugatePair_phase31 A.1 A.2 h

theorem cf31A5OriginalVariableOuterEscapingDArg_zero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) (v : CF31A5VariableOuterAmbient31 F) :
    let a := aerial x (cf31A5OriginalUnqualifiedInnerAirIndex31 F ha hAll e.val.1)
    let Δ := y (cfRealExactGroundMark31 F) - y (cfRealExactGroundOutside31 F j)
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    let g := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimDirectPair31 e) q.2
    let h := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimReflectedPair31 e) q.2
    (dArg (g z) (fderiv ℝ g z v) - dArg (h z) (fderiv ℝ h z v)) / (2*Real.pi) =
      (2*(v.2.2*a.2/Δ)) / (2*Real.pi) := by
  intro a Δ z g h
  have eg : g z = (Δ,0) := by
    change cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimDirectPair31 e) z.2 = _
    rw [cf31A5OriginalVariableOuterDirectGap_read31 F ha hAll e j he z]
    change (Δ+(0:ℝ)*a.1,(0:ℝ)*a.2) = _
    simp only [zero_mul,add_zero]
  have eh : h z = (Δ,0) := by
    change cf31A5OriginalVariableOuterPairGap31 F ha hAll z.1 (cf31A5CodimReflectedPair31 e) z.2 = _
    rw [cf31A5OriginalVariableOuterReflectedGap_read31 F ha hAll e j he z]
    change (Δ+(0:ℝ)*a.1,-((0:ℝ)*a.2)) = _
    simp only [zero_mul,add_zero,neg_zero]
  have hp : 0 < radius (g z) :=
    (cf31A5OriginalVariableOuterEscapingPhase_zero31 F ha hAll y hy e j he x).1.1
  have hΔ : Δ ≠ 0 := by
    rw [eg] at hp
    intro e0
    rw [e0] at hp
    exact (not_lt_of_ge (show radius (((0,0) : ℝ × ℝ)) ≤ 0 by norm_num [radius])) hp
  let d := v.1 (cfRealExactGroundMark31 F) - v.1 (cfRealExactGroundOutside31 F j)
  have ed : fderiv ℝ g z v = (d+v.2.2*a.1,v.2.2*a.2) :=
    (cf31A5OriginalVariableOuterEscapingGaps_fderiv_zero31 F ha hAll e j he y x v).1
  have er : fderiv ℝ h z v = (d+v.2.2*a.1,-(v.2.2*a.2)) :=
    (cf31A5OriginalVariableOuterEscapingGaps_fderiv_zero31 F ha hAll e j he y x v).2
  rw [ed,er,eg,eh]
  apply congrArg (fun r : ℝ => r/(2*Real.pi))
  change (Δ*(v.2.2*a.2)-(0:ℝ)*(d+v.2.2*a.1))/(Δ*Δ+0*0) -
    (Δ*(-(v.2.2*a.2))-(0:ℝ)*(d+v.2.2*a.1))/(Δ*Δ+0*0) = 2*(v.2.2*a.2/Δ)
  simp only [zero_mul,sub_zero,add_zero]
  field_simp [hΔ] <;> ring

theorem cf31A5OriginalVariableOuterEscapingDArg_faceTangent31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y)
    (x : CF31A5InnerAmbient31 F) (v : CF31A5VariableOuterAmbient31 F) (hv : v.2.2 = 0) :
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    let g := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimDirectPair31 e) q.2
    let h := fun q : CF31A5VariableOuterAmbient31 F =>
      cf31A5OriginalVariableOuterPairGap31 F ha hAll q.1 (cf31A5CodimReflectedPair31 e) q.2
    (dArg (g z) (fderiv ℝ g z v) - dArg (h z) (fderiv ℝ h z v)) / (2*Real.pi) = 0 := by
  intro z g h
  have H := cf31A5OriginalVariableOuterEscapingDArg_zero31 F ha hAll e j he y hy x v
  dsimp only at H
  exact H.trans (by simp only [hv,zero_mul,zero_div,mul_zero])

#print axioms cf31A5OriginalVariableOuterEscapingPhase_rationalRead31
#print axioms cf31A5OriginalVariableOuterEscapingDArg_zero31
#print axioms cf31A5OriginalVariableOuterEscapingDArg_faceTangent31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
