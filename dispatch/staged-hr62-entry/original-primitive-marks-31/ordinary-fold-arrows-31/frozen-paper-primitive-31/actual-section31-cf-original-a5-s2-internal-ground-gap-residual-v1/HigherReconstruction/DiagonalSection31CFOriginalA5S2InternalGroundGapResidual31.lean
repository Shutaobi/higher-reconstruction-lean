import HigherReconstruction.DiagonalSection31CFOriginalForgetReadsHarmonicPhase31
import HigherReconstruction.DiagonalAngularFaceStarDomain

/-! In the actual S₂ chart with one moving aerial source and retained
interior ground label j, both source and its reflection are at the
same lower-ancestor scale as j. Therefore *both* original harmonic
gaps have the common factor η. This is not the escaping-ground case
and it does not identify the compactified chart beyond this collar. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
namespace Star.StarCluster.Index

variable {b m s l : ℕ}

def cf31InternalGroundDirectResidual31 (y : Fin s → ℝ) (j : Fin s) : ℝ × ℝ :=
  (-y j, 1)

def cf31InternalGroundReflectedResidual31 (y : Fin s → ℝ) (j : Fin s) : ℝ × ℝ :=
  (-y j, -1)

theorem cf31InternalGround_sameCommonScale31 (C : Index m s l) (η : ℝ)
    (y : Fin s → ℝ) (x : Chart ℝ b (l+1)) (j : Fin s) :
    let X := C.chart η y x
    let q : Vertex (b+1) m := .inr (C.split.symm (.inl j))
    aerial X moving - point X q = η • cf31InternalGroundDirectResidual31 y j ∧
    bar (aerial X moving) - point X q = η • cf31InternalGroundReflectedResidual31 y j := by
  let q : Vertex (b+1) m := .inr (C.split.symm (.inl j))
  let a : ℝ := x (.inr C.mark)
  have hq : point (C.chart η y x) q = (a + η * y j, 0) := by
    change ((C.chart η y x) (.inr (C.split.symm (.inl j))), (0:ℝ)) = (a + η * y j, 0)
    simp only [chart, Equiv.apply_symm_apply, Sum.elim_inl, a]
  have hp : aerial (C.chart η y x) moving = (a,η) := C.moving_point η y x
  change aerial (C.chart η y x) moving - point (C.chart η y x) q =
    η • cf31InternalGroundDirectResidual31 y j ∧
    bar (aerial (C.chart η y x) moving) - point (C.chart η y x) q =
    η • cf31InternalGroundReflectedResidual31 y j
  rw [hp,hq]
  constructor
  · apply Prod.ext
    · change a - (a + η * y j) = η * (-y j)
      ring
    · change η - 0 = η * 1
      rw [sub_zero,mul_one]
  · apply Prod.ext
    · change a - (a + η * y j) = η * (-y j)
      ring
    · change -η - 0 = η * (-1)
      ring

theorem cf31InternalGround_residualRadii31 (y : Fin s → ℝ) (j : Fin s) :
    0 < radius (cf31InternalGroundDirectResidual31 y j) ∧
      0 < radius (cf31InternalGroundReflectedResidual31 y j) := by
  have hs := mul_self_nonneg (y j)
  constructor
  · change 0 < (-(y j)) * (-(y j)) + (1:ℝ)*1
    nlinarith only [hs]
  · change 0 < (-(y j)) * (-(y j)) + (-1:ℝ)*(-1)
    nlinarith only [hs]

end Star.StarCluster.Index
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index.cf31InternalGround_sameCommonScale31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.StarCluster.Index.cf31InternalGround_residualRadii31
