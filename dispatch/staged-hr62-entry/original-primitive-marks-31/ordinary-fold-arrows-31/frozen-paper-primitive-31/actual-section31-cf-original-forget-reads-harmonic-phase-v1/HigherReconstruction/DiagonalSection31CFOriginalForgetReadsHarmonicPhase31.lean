import HigherReconstruction.DiagonalSection31CFOriginalForgetPhaseRadii31

/-! The open restriction of the harmonic eye phase or its lower interval
is the printed phase, via the actual labelled open quotient maps. No
small top graph or compactification is constructed here. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

def cf31AerialPairPhase (U : cf31OriginalOpenOrbit 1 0) : ℝ × ℝ :=
  let x := (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=1) (m:=0)) U
  cf31HarmonicPairPhase (aerial x.val 0) (aerial x.val 1)

def cf31GroundPairPhase (U : cf31OriginalOpenOrbit 0 1) : ℝ × ℝ :=
  let x := (cfOriginalConfAffineOrbitEquiv31 (K:=ℝ) (b:=0) (m:=1)) U
  cf31HarmonicPairPhase (aerial x.val 0) (point x.val (.inr 0))

private theorem cf31HarmonicPairPhase_forget_read (G : Graph b m) (e : Slot b m)
    (A : CFConfPlus31 ℝ b m) (u v : ℝ × ℝ) (p : CFPositiveAffine31 ℝ)
    (h₀ : cfAffinePoint31 p.val.1 p.val.2 u = A.air (G.src e))
    (h₁ : cfAffinePoint31 p.val.1 p.val.2 v = cf31ConfVertex A (G.dst e)) :
    cf31HarmonicPairPhase u v = cf31ConfEdgePhase G e A := by
  have hd : 0 < radius (cfAffinePoint31 p.val.1 p.val.2 u - cfAffinePoint31 p.val.1 p.val.2 v) := by
    rw [h₀, h₁]
    exact (cf31ConfEdge_radii_pos G e A).1
  have hr : 0 < radius (bar (cfAffinePoint31 p.val.1 p.val.2 u) - cfAffinePoint31 p.val.1 p.val.2 v) := by
    rw [h₀, h₁]
    exact (cf31ConfEdge_radii_pos G e A).2
  calc
    cf31HarmonicPairPhase u v =
        cf31HarmonicPairPhase (cfAffinePoint31 p.val.1 p.val.2 u) (cfAffinePoint31 p.val.1 p.val.2 v) :=
      (cf31HarmonicPairPhase_affine_of_transformed_pos u v _ _ p.property hd hr).symm
    _ = cf31ConfEdgePhase G e A := by rw [h₀, h₁]; rfl

theorem cf31ForgetAerialOrbit_phase (G : Graph b m) (e : Slot b m) (j : Fin (b+1))
    (h : G.dst e = Sum.inl j) (U : cf31OriginalOpenOrbit b m) :
    cf31AerialPairPhase (cf31ForgetAerialOrbit G e j h U) = cf31OrbitEdgePhase G e U := by
  refine Quotient.inductionOn U ?_
  intro A
  let B := cf31ForgetAerialConfig G e j h A
  let y := cfNormalizeAffine31 B
  let p : CFPositiveAffine31 ℝ := ⟨B.air 0, B.positive 0⟩
  have hB : cfRestoreAffine31 p y = B :=
    (cfOriginalConfigAffineEquiv31 (K:=ℝ) (b:=1) (m:=0)).symm_apply_apply B
  have h₀ : cfAffinePoint31 p.val.1 p.val.2 (aerial y.val 0) = A.air (G.src e) :=
    congrArg (fun Z : CFConfPlus31 ℝ 1 0 => Z.air 0) hB
  have h₁ : cfAffinePoint31 p.val.1 p.val.2 (aerial y.val 1) = cf31ConfVertex A (G.dst e) := by
    rw [h]
    exact congrArg (fun Z : CFConfPlus31 ℝ 1 0 => Z.air 1) hB
  rw [cf31OrbitEdgePhase_mk]
  exact cf31HarmonicPairPhase_forget_read G e A (aerial y.val 0) (aerial y.val 1) p h₀ h₁

theorem cf31ForgetGroundOrbit_phase (G : Graph b m) (e : Slot b m) (j : Fin m)
    (h : G.dst e = Sum.inr j) (U : cf31OriginalOpenOrbit b m) :
    cf31GroundPairPhase (cf31ForgetGroundOrbit G e j U) = cf31OrbitEdgePhase G e U := by
  refine Quotient.inductionOn U ?_
  intro A
  let B := cf31ForgetGroundConfig G e j A
  let y := cfNormalizeAffine31 B
  let p : CFPositiveAffine31 ℝ := ⟨B.air 0, B.positive 0⟩
  have hB : cfRestoreAffine31 p y = B :=
    (cfOriginalConfigAffineEquiv31 (K:=ℝ) (b:=0) (m:=1)).symm_apply_apply B
  have h₀ : cfAffinePoint31 p.val.1 p.val.2 (aerial y.val 0) = A.air (G.src e) :=
    congrArg (fun Z : CFConfPlus31 ℝ 0 1 => Z.air 0) hB
  have h₁ : cfAffinePoint31 p.val.1 p.val.2 (point y.val (.inr 0)) = cf31ConfVertex A (G.dst e) := by
    rw [h]
    rw [← cf31ConfVertex_restore]
    exact congrArg (fun Z : CFConfPlus31 ℝ 0 1 => cf31ConfVertex Z (.inr 0)) hB
  rw [cf31OrbitEdgePhase_mk]
  exact cf31HarmonicPairPhase_forget_read G e A (aerial y.val 0) (point y.val (.inr 0)) p h₀ h₁

#print axioms cf31ForgetAerialOrbit_phase
#print axioms cf31ForgetGroundOrbit_phase
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
