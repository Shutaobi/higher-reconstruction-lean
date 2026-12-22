import HigherReconstruction.DiagonalSection31CFOriginalARRTWOpenCentredRead31
import HigherReconstruction.DiagonalSection31CFOriginalA8NativeInteriorPullbackForm31
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The actual centered-section pullback of the ordered A.8 angle forms
on the original first-aerial chamber. The phase is evaluated at the
direct and reflected gaps of the same labeled ambient point. Pointwise
agreement supplies the neighborhood germ used by the already verified
7895 wedge and coefficient lemmas; this specializes its existing derivative/wedge result to the literal
composite; chain-rule evaluation in ambient directions is separate.
There is no Jacobian or corner hypothesis. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
variable {b n : ℕ}

def cf31ARRTWAmbientAerial (z : CF31A8AffineFrame b n) (i : Fin (b+1)) : ℝ × ℝ :=
  Fin.cases (z (.inl false), z (.inl true))
    (fun j => (z (.inr (.inl (j,false))), z (.inr (.inl (j,true))))) i

def cf31ARRTWAmbientVertex (z : CF31A8AffineFrame b n) : Vertex b n → ℝ × ℝ
  | .inl i => cf31ARRTWAmbientAerial z i
  | .inr j => (z (.inr (.inr j)), 0)

def cf31ARRTWAmbientEdgePhase (G : Graph b n) (e : Slot b n) (z : CF31A8AffineFrame b n) :
    ℝ × ℝ := cf31HarmonicPairPhase (cf31ARRTWAmbientAerial z (G.src e)) (cf31ARRTWAmbientVertex z (G.dst e))

private theorem cf31ARRTWAmbientAerial_raw31 (U : CFConfPlus31 ℝ b n) (i : Fin (b+1)) :
    cf31ARRTWAmbientAerial (cf31A8AffineOutput U) i = U.air i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem cf31ARRTWAmbientVertex_raw31 (U : CFConfPlus31 ℝ b n) (i : Vertex b n) :
    cf31ARRTWAmbientVertex (cf31A8AffineOutput U) i = cf31ConfVertex U i := by
  rcases i with i | j
  · exact cf31ARRTWAmbientAerial_raw31 U i
  · rfl

private theorem cf31ARRTWAmbientEdgePhase_raw31 (G : Graph b n) (e : Slot b n)
    (U : CFConfPlus31 ℝ b n) :
    cf31ARRTWAmbientEdgePhase G e (cf31A8AffineOutput U) = cf31ConfEdgePhase G e U := by
  unfold cf31ARRTWAmbientEdgePhase cf31ConfEdgePhase
  rw [cf31ARRTWAmbientAerial_raw31, cf31ARRTWAmbientVertex_raw31]

def cf31ARRTWFirstAerialPhase (G : Graph b n) (e : Slot b n) (x : Chart ℝ b n) : ℝ × ℝ :=
  cf31ARRTWAmbientEdgePhase G e (cf31ARRTWAmbientSection x)

theorem cf31ARRTWFirstAerialPhase_read31
    (G : Graph b n) (e : Slot b n) (x : OpenChart ℝ b n) :
    cf31ARRTWFirstAerialPhase G e x.val = cf31PrintedEdgePhase G x.val e := by
  unfold cf31ARRTWFirstAerialPhase
  rw [← cf31ARRTWOpenSectionRaw_ambient31 x, cf31ARRTWAmbientEdgePhase_raw31]
  exact cf31ARRTWOpenSectionRaw_phase31 G e x

theorem cf31ARRTWFirstAerialPhase_hasFDerivAt31
    (G : Graph b n) (e : Slot b n) (x : OpenChart ℝ b n) :
    HasFDerivAt (cf31ARRTWFirstAerialPhase G e)
      (fderiv ℝ (fun y : Chart ℝ b n => cf31PrintedEdgePhase G y e) x.val) x.val :=
  cf31OriginalA8_nativePullbackPhaseFDeriv31 G (cf31ARRTWFirstAerialPhase G)
    (cf31ARRTWFirstAerialPhase_read31 G) x e

theorem cf31ARRTWFirstAerialWedge_read31 (G : Graph b n) (x : OpenChart ℝ b n)
    (v : Slot b n → Chart ℝ b n) :
    (Matrix.of (fun e j => cf31CircleForm (cf31ARRTWFirstAerialPhase G e x.val)
      (fderiv ℝ (cf31ARRTWFirstAerialPhase G e) x.val (v j)) / (2 * Real.pi)) :
      Matrix (Slot b n) (Slot b n) ℝ).det = cf31NormalizedA8WedgeEval G x.val v :=
  cf31OriginalA8_nativePullbackForm31 G (cf31ARRTWFirstAerialPhase G)
    (cf31ARRTWFirstAerialPhase_read31 G) x v

#print axioms cf31ARRTWFirstAerialPhase_read31
#print axioms cf31ARRTWFirstAerialPhase_hasFDerivAt31
#print axioms cf31ARRTWFirstAerialWedge_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
