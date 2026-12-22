import HigherReconstruction.DiagonalSection31CFOriginalLabelledOrbitForget31
import HigherReconstruction.DiagonalSection31CFPrintedEdgePhaseAffine31

/-! An actual positive-affine quotient carries the very same harmonic
circle phase on each original ordered edge. In particular both open
forgetting maps preserve the circle-valued angle, before differentiating. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

abbrev cf31OriginalOpenOrbit (b m : ℕ) := cf31OriginalOpenOrbitOver ℝ b m

def cf31HarmonicPairPhase (p q : ℝ × ℝ) : ℝ × ℝ :=
  cf31PhaseMul (cf31UnitPhase (p-q)) (bar (cf31UnitPhase (bar p-q)))

def cf31ConfVertex (U : CFConfPlus31 ℝ b m) : Vertex b m → ℝ × ℝ
  | .inl i => U.air i
  | .inr j => (U.real j, 0)

def cf31ConfEdgePhase (G : Graph b m) (e : Slot b m) (U : CFConfPlus31 ℝ b m) : ℝ × ℝ :=
  cf31HarmonicPairPhase (U.air (G.src e)) (cf31ConfVertex U (G.dst e))

private theorem harmonicPair_affine31 (p q : ℝ × ℝ)
    (h : 0 < radius (p-q)) (h' : 0 < radius (bar p-q))
    (a s : ℝ) (hs : 0 < s) :
    cf31HarmonicPairPhase (cfAffinePoint31 a s p) (cfAffinePoint31 a s q) =
      cf31HarmonicPairPhase p q := by
  unfold cf31HarmonicPairPhase
  rw [cfAffinePoint_bar31, cfAffinePoint_difference31, cfAffinePoint_difference31,
    cf31UnitPhase_pos_smul s hs _ h, cf31UnitPhase_pos_smul s hs _ h']

theorem cf31ConfVertex_restore (p : CFPositiveAffine31 ℝ) (x : OpenChart ℝ b m)
    (i : Vertex b m) :
    cf31ConfVertex (cfRestoreAffine31 p x) i =
      cfAffinePoint31 p.val.1 p.val.2 (point x.val i) := by
  cases i with
  | inl j => rfl
  | inr j =>
    change (p.val.1 + p.val.2 * x.val (.inr j), (0:ℝ)) =
      (p.val.1 + p.val.2 * x.val (.inr j), p.val.2 * 0)
    rw [mul_zero]

theorem cf31ConfEdgePhase_restore (G : Graph b m) (e : Slot b m)
    (p : CFPositiveAffine31 ℝ) (x : OpenChart ℝ b m) :
    cf31ConfEdgePhase G e (cfRestoreAffine31 p x) = cf31PrintedEdgePhase G x.val e := by
  rw [cf31ConfEdgePhase, cf31ConfVertex_restore]
  change cf31HarmonicPairPhase
      (cfAffinePoint31 p.val.1 p.val.2 (aerial x.val (G.src e)))
      (cfAffinePoint31 p.val.1 p.val.2 (point x.val (G.dst e))) =
    cf31HarmonicPairPhase (aerial x.val (G.src e)) (point x.val (G.dst e))
  exact harmonicPair_affine31 _ _ (printedCF_directRadius_pos31 G x e)
    (printedCF_reflectedRadius_pos31 G x e) _ _ p.property

theorem cf31ConfEdgePhase_normalized (G : Graph b m) (e : Slot b m) (U : CFConfPlus31 ℝ b m) :
    cf31ConfEdgePhase G e U = cf31PrintedEdgePhase G (cfNormalizeAffine31 U).val e := by
  let p : CFPositiveAffine31 ℝ := ⟨U.air 0, U.positive 0⟩
  have h : cfRestoreAffine31 p (cfNormalizeAffine31 U) = U :=
    (cfOriginalConfigAffineEquiv31 (K:=ℝ) (b:=b) (m:=m)).symm_apply_apply U
  exact (congrArg (cf31ConfEdgePhase G e) h.symm).trans
    (cf31ConfEdgePhase_restore G e p (cfNormalizeAffine31 U))

def cf31OrbitEdgePhase (G : Graph b m) (e : Slot b m) (U : cf31OriginalOpenOrbit b m) : ℝ × ℝ :=
  cf31PrintedEdgePhase G ((cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=b) (m:=m)) U).val e

theorem cf31OrbitEdgePhase_mk (G : Graph b m) (e : Slot b m) (U : CFConfPlus31 ℝ b m) :
    cf31OrbitEdgePhase G e (Quotient.mk _ U) = cf31ConfEdgePhase G e U :=
  (cf31ConfEdgePhase_normalized G e U).symm

#print axioms cf31ConfVertex_restore
#print axioms cf31ConfEdgePhase_restore
#print axioms cf31ConfEdgePhase_normalized
#print axioms cf31OrbitEdgePhase_mk
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
