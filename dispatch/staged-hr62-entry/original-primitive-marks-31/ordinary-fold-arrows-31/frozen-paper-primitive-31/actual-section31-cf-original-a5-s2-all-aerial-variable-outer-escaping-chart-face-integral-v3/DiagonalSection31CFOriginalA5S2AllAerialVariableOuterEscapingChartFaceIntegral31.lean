import HigherReconstruction.DiagonalSection31CFOriginalA5S2AllAerialVariableOuterEscapingChartJet31
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod

/-! The original ordered codimension wedge on the genuine variable-
outer S₂ face has a zero edge column when an arc escapes. The chart
representatives are the actual ARRTW phases of the same retained
pairs; their first jets are recovered from the strictly inward read.
The local signed integral is therefore zero with the given chart
orientation density. This neither installs the full atlas nor claims
a global Stokes or oriented integration theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
open FaceCensus Motion.Stokes.Configuration MeasureTheory

variable {b m : ℕ} {G : Codim b m} (F : RealFace G)
variable (ha : 0 < F.aerials.card) (hAll : F.aerials = Finset.univ)

theorem cf31A5OriginalVariableOuterEscapingPhase_chartTangent31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y) (x : CF31A5InnerAmbient31 F)
    (O : Set (CF31A5VariableOuterAmbient31 F)) (hO : IsOpen O) (hzO : (y,(x,0)) ∈ O)
    (θ : CF31A5VariableOuterAmbient31 F → ℝ × ℝ) (hθ : ContDiffOn ℝ 1 θ O)
    (κ : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))) → ↥(cf31ARRTWOpenEllipsoidClosure31 b m))
    (inward : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      0 < q.val.2.2 → ∃ U : CFConfPlus31 ℝ b m,
        (κ q).val = cf31ARRTWOpenEllipsoid31 U ∧
        cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll q.val.1 q.val.2)
    (read : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      θ q.val = cf31ARRTWOriginalCodimPhase31 e (κ q).val)
    (v : CF31A5VariableOuterAmbient31 F) (hv : v.2.2 = 0) :
    let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
    cf31CircleForm (θ z) (fderiv ℝ θ z v) / (2*Real.pi) = 0 := by
  intro z
  let Θ := fun q : CF31A5VariableOuterAmbient31 F =>
    cf31A5OriginalVariableOuterEscapingPhase31 F ha hAll q.1 e q.2
  have jets : θ z = Θ z ∧ fderiv ℝ θ z = fderiv ℝ Θ z :=
    cf31A5OriginalVariableOuterEscapingPhase_chartJet31 F ha hAll e j he y hy x
      O hO hzO θ hθ κ inward read
  rw [jets.1,jets.2]
  exact (cf31A5OriginalVariableOuterEscapingPhase_fderivCircle_zero31 F ha hAll e j he y hy x v).trans
    (cf31A5OriginalVariableOuterEscapingDArg_faceTangent31 F ha hAll e j he y hy x v hv)

def cf31A5OriginalVariableOuterChartFaceMatrix31
    (θ : ↥G.arcs → CF31A5VariableOuterAmbient31 F → ℝ × ℝ)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (z : CF31A5VariableOuterAmbient31 F)
    (v : Fin G.arcs.card → CF31A5VariableOuterAmbient31 F) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) ℝ :=
  Matrix.of fun s t =>
    cf31CircleForm (θ (edges t) z) (fderiv ℝ (θ (edges t)) z (v s)) / (2*Real.pi)

theorem cf31A5OriginalVariableOuterChartFaceWedge_escapeZero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (y : CF31A5VariableOuterSites31 F) (hy : StrictMono y) (x : CF31A5InnerAmbient31 F)
    (O : Set (CF31A5VariableOuterAmbient31 F)) (hO : IsOpen O) (hzO : (y,(x,0)) ∈ O)
    (θ : ↥G.arcs → CF31A5VariableOuterAmbient31 F → ℝ × ℝ)
    (hθ : ContDiffOn ℝ 1 (θ e) O)
    (κ : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))) → ↥(cf31ARRTWOpenEllipsoidClosure31 b m))
    (inward : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      0 < q.val.2.2 → ∃ U : CFConfPlus31 ℝ b m,
        (κ q).val = cf31ARRTWOpenEllipsoid31 U ∧
        cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll q.val.1 q.val.2)
    (read : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      θ e q.val = cf31ARRTWOriginalCodimPhase31 e (κ q).val)
    (edges : Fin G.arcs.card ≃ ↥G.arcs) (v : Fin G.arcs.card → CF31A5VariableOuterAmbient31 F)
    (hv : ∀ s, (v s).2.2 = 0) :
    (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (y,(x,0)) v).det = 0 := by
  let c := edges.symm e
  apply Matrix.det_eq_zero_of_column_eq_zero c
  intro s
  let z : CF31A5VariableOuterAmbient31 F := (y,(x,0))
  change cf31CircleForm (θ (edges c) z) (fderiv ℝ (θ (edges c)) z (v s)) / (2*Real.pi) = 0
  rw [show edges c = e from edges.apply_symm_apply e]
  exact cf31A5OriginalVariableOuterEscapingPhase_chartTangent31 F ha hAll e j he y hy x
    O hO hzO (θ e) hθ κ inward read (v s) (hv s)

theorem cf31A5OriginalVariableOuterChartFaceIntegral_escapeZero31
    (e : ↥G.arcs) (j : {j : Fin m // j ∉ F.grounds}) (he : e.val.2 = .inr j.val)
    (O : Set (CF31A5VariableOuterAmbient31 F)) (hO : IsOpen O)
    (θ : ↥G.arcs → CF31A5VariableOuterAmbient31 F → ℝ × ℝ)
    (hθ : ContDiffOn ℝ 1 (θ e) O)
    (κ : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))) → ↥(cf31ARRTWOpenEllipsoidClosure31 b m))
    (inward : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      0 < q.val.2.2 → ∃ U : CFConfPlus31 ℝ b m,
        (κ q).val = cf31ARRTWOpenEllipsoid31 U ∧
        cf31DoubleOpenPoint U = cf31A5OriginalVariableOuterDoubled31 F ha hAll q.val.1 q.val.2)
    (read : ∀ q : ↥(O ∩ ({q : CF31A5VariableOuterAmbient31 F | 0 ≤ q.2.2} :
        Set (CF31A5VariableOuterAmbient31 F))),
      θ e q.val = cf31ARRTWOriginalCodimPhase31 e (κ q).val)
    (ν : MeasureTheory.Measure (CF31A5VariableOuterSites31 F))
    (μ : MeasureTheory.Measure (CF31A5InnerAmbient31 F))
    (P : Set (CF31A5VariableOuterSites31 F × CF31A5InnerAmbient31 F)) (hMeas : MeasurableSet P)
    (hP : ∀ p ∈ P, StrictMono p.1 ∧ (p.1,(p.2,0)) ∈ O)
    (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (v : (CF31A5VariableOuterSites31 F × CF31A5InnerAmbient31 F) →
      Fin G.arcs.card → CF31A5VariableOuterAmbient31 F)
    (hv : ∀ p ∈ P, ∀ s, (v p s).2.2 = 0)
    (signDensity : (CF31A5VariableOuterSites31 F × CF31A5InnerAmbient31 F) → ℝ) :
    (∫ p in P, signDensity p *
      (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (p.1,(p.2,0)) (v p)).det ∂(ν.prod μ)) = 0 := by
  have h0 : Set.EqOn
      (fun p => signDensity p *
        (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (p.1,(p.2,0)) (v p)).det)
      (fun _ => (0:ℝ)) P := by
    intro p hp
    have hd := cf31A5OriginalVariableOuterChartFaceWedge_escapeZero31 F ha hAll e j he
      p.1 (hP p hp).1 p.2 O hO (hP p hp).2 θ hθ κ inward read edges (v p) (hv p hp)
    change signDensity p *
      (cf31A5OriginalVariableOuterChartFaceMatrix31 F θ edges (p.1,(p.2,0)) (v p)).det = 0
    rw [hd,mul_zero]
  exact (setIntegral_congr_fun (μ:=ν.prod μ) hMeas h0).trans (integral_zero _ _)

#print axioms cf31A5OriginalVariableOuterEscapingPhase_chartTangent31
#print axioms cf31A5OriginalVariableOuterChartFaceWedge_escapeZero31
#print axioms cf31A5OriginalVariableOuterChartFaceIntegral_escapeZero31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace.RealFace
end
