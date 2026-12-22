import HigherReconstruction.DiagonalSection31CFOriginalARRTWActualWeightedCenterHemisphere31
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Genuine smoothness of both local parent center coordinate
maps in the labelled finite real ambient product. The inverse
uses the same weighted dot and positive square root, not a
separately named smooth weighted sphere chart. -/
noncomputable section
open scoped BigOperators
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {J : Type*} [Fintype J]

private theorem cf31ARRTWCenterDot_contDiff31 {k : WithTop ℕ∞}
    (m : J → ℕ) :
    ContDiff ℝ k (fun z : (J → ℝ × ℝ) × (J → ℝ × ℝ) => cf31ARRTWCenterDot31 m z.1 z.2) := by
  classical
  unfold cf31ARRTWCenterDot31
  apply contDiff_finset_sum
  intro j _
  have p (i : J) : ContDiff ℝ k (fun z : (J → ℝ × ℝ) × (J → ℝ × ℝ) => z.1 i) :=
    (contDiff_apply ℝ (ℝ × ℝ) i).comp contDiff_fst
  have q (i : J) : ContDiff ℝ k (fun z : (J → ℝ × ℝ) × (J → ℝ × ℝ) => z.2 i) :=
    (contDiff_apply ℝ (ℝ × ℝ) i).comp contDiff_snd
  exact contDiff_const.mul (((p j).fst.mul (q j).fst).add ((p j).snd.mul (q j).snd))

theorem cf31ARRTWCenterOrthogonal_contDiff31 {k : WithTop ℕ∞}
    (m : J → ℕ) (u : J → ℝ × ℝ) :
    ContDiff ℝ k (cf31ARRTWCenterOrthogonal31 m u) := by
  have h : ContDiff ℝ k (fun x : J → ℝ × ℝ => cf31ARRTWCenterDot31 m x u) :=
    (cf31ARRTWCenterDot_contDiff31 m).comp (contDiff_id.prodMk contDiff_const)
  exact contDiff_id.sub (h.smul contDiff_const)

theorem cf31ARRTWCenterHemisphere_contDiffOn31 {k : WithTop ℕ∞} (m : J → ℕ) (u : J → ℝ × ℝ) :
    ContDiffOn ℝ k (cf31ARRTWCenterHemisphere31 m u) {v | cf31ARRTWCenterDot31 m v v < 1} := by
  let O : Set (J → ℝ × ℝ) := {v | cf31ARRTWCenterDot31 m v v < 1}
  have hd : ContDiff ℝ k (fun v : J → ℝ × ℝ => cf31ARRTWCenterDot31 m v v) :=
    (cf31ARRTWCenterDot_contDiff31 m).comp (contDiff_id.prodMk contDiff_id)
  have ha : ContDiffOn ℝ k (fun v : J → ℝ × ℝ => 1 - cf31ARRTWCenterDot31 m v v) O :=
    (contDiff_const.sub hd).contDiffOn
  have hs := ha.sqrt (fun v (hv : cf31ARRTWCenterDot31 m v v < 1) => (sub_pos.mpr hv).ne')
  exact contDiff_id.contDiffOn.add (hs.smul contDiff_const)

#print axioms cf31ARRTWCenterOrthogonal_contDiff31
#print axioms cf31ARRTWCenterHemisphere_contDiffOn31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
