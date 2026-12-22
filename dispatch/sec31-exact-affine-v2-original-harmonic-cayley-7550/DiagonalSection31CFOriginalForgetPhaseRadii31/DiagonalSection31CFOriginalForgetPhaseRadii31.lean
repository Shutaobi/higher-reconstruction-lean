import HigherReconstruction.DiagonalSection31CFOriginalOrbitHarmonicPhase31

/-! No argument branch is needed on the original labelled open
configuration: both harmonic denominators are positive on every
raw representative, not only in the large normalized chart. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
variable {b m : ℕ}

theorem cf31Radius_pos_smul_square (s : ℝ) (z : ℝ × ℝ) :
    radius (s • z) = (s*s)*radius z := by
  change (s*z.1)*(s*z.1)+(s*z.2)*(s*z.2) = (s*s)*(z.1*z.1+z.2*z.2)
  ring

theorem cf31ConfEdge_radii_pos (G : Graph b m) (e : Slot b m) (U : CFConfPlus31 ℝ b m) :
    0 < radius (U.air (G.src e) - cf31ConfVertex U (G.dst e)) ∧
      0 < radius (bar (U.air (G.src e)) - cf31ConfVertex U (G.dst e)) := by
  let x := cfNormalizeAffine31 U
  let q : CFPositiveAffine31 ℝ := ⟨U.air 0, U.positive 0⟩
  have hU : cfRestoreAffine31 q x = U :=
    (cfOriginalConfigAffineEquiv31 (K:=ℝ) (b:=b) (m:=m)).symm_apply_apply U
  rw [← hU, cf31ConfVertex_restore]
  change
    0 < radius (cfAffinePoint31 q.val.1 q.val.2 (aerial x.val (G.src e)) -
      cfAffinePoint31 q.val.1 q.val.2 (point x.val (G.dst e))) ∧
    0 < radius (bar (cfAffinePoint31 q.val.1 q.val.2 (aerial x.val (G.src e))) -
      cfAffinePoint31 q.val.1 q.val.2 (point x.val (G.dst e)))
  rw [cfAffinePoint_bar31, cfAffinePoint_difference31, cfAffinePoint_difference31,
    cf31Radius_pos_smul_square, cf31Radius_pos_smul_square]
  exact ⟨mul_pos (mul_pos q.property q.property) (printedCF_directRadius_pos31 G x e),
    mul_pos (mul_pos q.property q.property) (printedCF_reflectedRadius_pos31 G x e)⟩

theorem cf31HarmonicPairPhase_affine_of_transformed_pos
    (u v : ℝ × ℝ) (a s : ℝ) (hs : 0 < s)
    (hd : 0 < radius (cfAffinePoint31 a s u - cfAffinePoint31 a s v))
    (hr : 0 < radius (bar (cfAffinePoint31 a s u) - cfAffinePoint31 a s v)) :
    cf31HarmonicPairPhase (cfAffinePoint31 a s u) (cfAffinePoint31 a s v) =
      cf31HarmonicPairPhase u v := by
  rw [cfAffinePoint_difference31, cf31Radius_pos_smul_square] at hd
  rw [cfAffinePoint_bar31, cfAffinePoint_difference31, cf31Radius_pos_smul_square] at hr
  have pd : 0 < radius (u-v) := pos_of_mul_pos_right hd (mul_pos hs hs).le
  have pr : 0 < radius (bar u-v) := pos_of_mul_pos_right hr (mul_pos hs hs).le
  unfold cf31HarmonicPairPhase
  rw [cfAffinePoint_bar31, cfAffinePoint_difference31, cfAffinePoint_difference31,
    cf31UnitPhase_pos_smul s hs _ pd, cf31UnitPhase_pos_smul s hs _ pr]

#print axioms cf31Radius_pos_smul_square
#print axioms cf31ConfEdge_radii_pos
#print axioms cf31HarmonicPairPhase_affine_of_transformed_pos
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
