import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceCensus
import Batteries.Tactic.OpenPrivate

/-! The exact ordered A.5 arcs on the original open configuration.
No padding to an A.8 graph. The two denominator checks are the same
checked primitive inequalities evaluated on each actual ordered pair. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus

open private cfRadius_pos_of_ne_zero31 cfPoint_ne_aerial_of_proper31 cfBarAerial_ne_point31
  from HigherReconstruction.DiagonalBRTVOriginalCFOpenChartDenominators31

def cf31PrintedOrderedPairPhase31 {b n : ℕ}
    (x : Chart ℝ b n) (i : Fin (b+1)) (j : Vertex b n) : ℝ × ℝ :=
  cf31HarmonicPairPhase (aerial x i) (point x j)

def cf31PrintedCodimArcPhase31 {b n : ℕ} {G : Codim b n}
    (x : Chart ℝ b n) (e : ↥G.arcs) : ℝ × ℝ :=
  cf31PrintedOrderedPairPhase31 x e.val.1 e.val.2

theorem cf31PrintedCodimArcPhase_openRead31 {b n : ℕ} {G : Codim b n}
    (x : Chart ℝ b n) (e : ↥G.arcs) :
    cf31PrintedCodimArcPhase31 x e =
      cf31PhaseMul (cf31UnitPhase (aerial x e.val.1 - point x e.val.2))
        (bar (cf31UnitPhase (bar (aerial x e.val.1) - point x e.val.2))) := rfl

theorem cf31PrintedOrderedPair_radii31 {b n : ℕ} (x : OpenChart ℝ b n)
    (i : Fin (b+1)) (j : Vertex b n) (h : j ≠ .inl i) :
    0 < radius (aerial x.val i - point x.val j) ∧
      0 < radius (bar (aerial x.val i) - point x.val j) :=
  ⟨cfRadius_pos_of_ne_zero31 (sub_ne_zero.mpr (fun he =>
    cfPoint_ne_aerial_of_proper31 x i j h he.symm)),
    cfRadius_pos_of_ne_zero31 (sub_ne_zero.mpr (cfBarAerial_ne_point31 x i j))⟩

theorem cf31PrintedCodimArc_radii31 {b n : ℕ} {G : Codim b n}
    (x : OpenChart ℝ b n) (e : ↥G.arcs) :
    0 < radius (aerial x.val e.val.1 - point x.val e.val.2) ∧
      0 < radius (bar (aerial x.val e.val.1) - point x.val e.val.2) :=
  cf31PrintedOrderedPair_radii31 x e.val.1 e.val.2 (G.proper e.val e.property)

#print axioms cf31PrintedCodimArcPhase_openRead31
#print axioms cf31PrintedOrderedPair_radii31
#print axioms cf31PrintedCodimArc_radii31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
