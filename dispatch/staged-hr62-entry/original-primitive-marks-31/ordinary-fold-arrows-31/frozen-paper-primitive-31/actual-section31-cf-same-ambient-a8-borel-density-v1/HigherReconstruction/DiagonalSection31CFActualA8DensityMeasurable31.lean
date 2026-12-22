import HigherReconstruction.DiagonalSection31CFActualOpenA8IntegrableRead31
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Instances.Matrix

/-! The frozen real A.8 determinant is Borel measurable. Its rational
entries use the original printed angle formula everywhere (Lean
division is total); on the original open chart they are the given
normalized angle covectors. This asserts no finite mass or Stokes law. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open scoped Classical

private theorem cf31Aerial_measurable {b n : ℕ} (i : Fin (b+1)) :
    Measurable (fun x : Chart ℝ b n => aerial x i) := by
  cases i using Fin.cases with
  | zero =>
    change Measurable (fun _ : Chart ℝ b n => ((0 : ℝ), (1 : ℝ)))
    exact measurable_const
  | succ i =>
    change Measurable (fun x : Chart ℝ b n => (x (.inl (i,false)), x (.inl (i,true))))
    exact (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inl (i,false))).prodMk
      (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inl (i,true)))

private theorem cf31Point_measurable {b n : ℕ} (t : Vertex b n) :
    Measurable (fun x : Chart ℝ b n => point x t) := by
  cases t with
  | inl i => exact cf31Aerial_measurable i
  | inr j =>
    change Measurable (fun x : Chart ℝ b n => (x (.inr j), (0 : ℝ)))
    exact (measurable_pi_apply (X := fun _ : Slot b n => ℝ) (.inr j)).prodMk
      measurable_const

private theorem cf31DArg_measurable {X : Type*} [MeasurableSpace X]
    {a b : X → ℝ} (ha : Measurable a) (hb : Measurable b) (v : ℝ × ℝ) :
    Measurable (fun x => dArg (a x, b x) v) := by
  change Measurable (fun x => (a x * v.2 - b x * v.1) / (a x * a x + b x * b x))
  exact ((ha.mul measurable_const).sub (hb.mul measurable_const)).div
    ((ha.mul ha).add (hb.mul hb))

theorem cf31ActualNormalizedA8Entry_measurable {b n : ℕ} (G : Graph b n)
    (e j : Slot b n) :
    Measurable (fun x : Chart ℝ b n =>
      printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e) / (2 * Real.pi)) := by
  let a (x : Chart ℝ b n) : ℝ × ℝ := aerial x (G.src e)
  let q (x : Chart ℝ b n) : ℝ × ℝ := point x (G.dst e)
  let u : Chart ℝ b n := Pi.single j 1
  have ha : Measurable a := cf31Aerial_measurable (G.src e)
  have hq : Measurable q := cf31Point_measurable (G.dst e)
  have hx : Measurable (fun x => (a x).1 - (q x).1) :=
    (measurable_fst.comp ha).sub (measurable_fst.comp hq)
  have hy : Measurable (fun x => (a x).2 - (q x).2) :=
    (measurable_snd.comp ha).sub (measurable_snd.comp hq)
  have hz : Measurable (fun x => -(a x).2 - (q x).2) :=
    (measurable_snd.comp ha).neg.sub (measurable_snd.comp hq)
  exact ((cf31DArg_measurable hx hy (speed u (G.src e) - tangent u (G.dst e))).sub
    (cf31DArg_measurable hx hz (bar (speed u (G.src e)) - tangent u (G.dst e)))).div
      measurable_const

theorem cf31AmbientNormalizedA8_measurable {b n : ℕ} (G : Graph b n) :
    Measurable (cf31AmbientNormalizedA8 G) := by
  let A (x : Chart ℝ b n) : Matrix (Slot b n) (Slot b n) ℝ :=
    Matrix.of (fun e j =>
      printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e) / (2 * Real.pi))
  have hm : Measurable A := by
    change Measurable (fun x : Chart ℝ b n => fun e j : Slot b n =>
      printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e) / (2 * Real.pi))
    exact measurable_pi_iff.mpr (fun e =>
      measurable_pi_iff.mpr (fun j => cf31ActualNormalizedA8Entry_measurable G e j))
  have hd : Continuous (fun M : Matrix (Slot b n) (Slot b n) ℝ => M.det) :=
    (continuous_id : Continuous (fun M : Matrix (Slot b n) (Slot b n) ℝ => M)).matrix_det
  exact hd.measurable.comp hm

theorem cf31ActualOpenNormalizedA8_measurable {b n : ℕ} (G : Graph b n) :
    Measurable (printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G) := by
  have h := (cf31AmbientNormalizedA8_measurable G).comp
    (measurable_subtype_coe :
      Measurable (Subtype.val : OpenChart ℝ b n → Chart ℝ b n))
  simpa only [Function.comp_def, cf31AmbientNormalizedA8_pull] using h

#print axioms cf31ActualNormalizedA8Entry_measurable
#print axioms cf31AmbientNormalizedA8_measurable
#print axioms cf31ActualOpenNormalizedA8_measurable
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
