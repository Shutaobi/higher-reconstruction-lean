import HigherReconstruction.DiagonalSection31CFOriginalA8LabelledForgetPhaseGerm31
import HigherReconstruction.DiagonalSection31CFOriginalA8CompactPhaseGerms31
import HigherReconstruction.DiagonalSection31ActualRealChartDomain31

/-! The original coefficient of a compact chart phase table, evaluated
on the literal A.8 coordinate frame. The labelled orbit comparison,
not an extra coefficient or weight assumption, supplies the open read. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

def cf31OriginalA8CompactPhaseCoefficient31
    (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : Slot b n → Chart ℝ b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (y : Chart ℝ b n) : ℝ :=
  (Matrix.of (fun e k => cf31CircleForm (Θ e y) (L e y (Pi.single k 1)) /
    (2 * Real.pi)) : Matrix (Slot b n) (Slot b n) ℝ).det

theorem cf31OriginalA8CompactPhaseCoefficient_labelledRead31
    {X : Type*} (G : Graph b n)
    (j : cf31OriginalOpenOrbit b n → X)
    (θ : Slot b n → X → ℝ × ℝ)
    (hAA : ∀ (e : Slot b n) (i : Fin (b+1)) (h : G.dst e = Sum.inl i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31AerialPairPhase (cf31ForgetAerialOrbit G e i h q))
    (hAG : ∀ (e : Slot b n) (i : Fin n) (_h : G.dst e = Sum.inr i)
      (q : cf31OriginalOpenOrbit b n), θ e (j q) =
      cf31GroundPairPhase (cf31ForgetGroundOrbit G e i q))
    (U : Set (Chart ℝ b n)) (f : Chart ℝ b n → Chart ℝ b n)
    (F : Chart ℝ b n → Chart ℝ b n →L[ℝ] Chart ℝ b n)
    (o : U → cf31OriginalOpenOrbit b n)
    (hcoord : ∀ z : U,
      ((cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)) (o z)).val = f z.val)
    (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : Slot b n → Chart ℝ b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (hrep : ∀ (z : U) (e : Slot b n), Θ e z.val = θ e (j (o z)))
    (hU : IsOpen U) {y : Chart ℝ b n} (hy : y ∈ U)
    (hf : HasFDerivAt f (F y) y) (hL : ∀ e, HasFDerivAt (Θ e) (L e y) y) :
    cf31OriginalA8CompactPhaseCoefficient31 Θ L y =
      cf31NormalizedA8WedgeEval G (f y) (fun k => F y (Pi.single k 1)) := by
  let χ := cfOriginalConfAffineOrbitEquiv31 (K := ℝ) (b := b) (m := n)
  let x := χ (o ⟨y, hy⟩)
  have hx : x.val = f y := hcoord ⟨y, hy⟩
  have hphase (e : Slot b n) :=
    cf31OriginalA8_labelledForgetPhaseGerm31 G j θ hAA hAG U f o hcoord Θ hrep hU hy e
  exact cf31NormalizedA8WedgeEval_compactPhaseGerms31 G x y f (F y) Θ
    (fun e => L e y) hx hf hL hphase

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8CompactPhaseCoefficient_labelledRead31
