import HigherReconstruction.HRMarkedCFAerialGaugeZeroNormalMatrix31

/-! The original outer aerial-anchor change, together with the actual
outward/inward normal coordinate in the zero face, is orientation
preserving on its joint normal and tangential slots. This is the
local jet determinant, not by itself a global orientation theorem. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}
set_option maxHeartbeats 1350000

omit [IsStrictOrderedRing K] in
theorem cfCFAerialSwapGaugeZeroNormalMatrix_det31 (i : Fin b) (x : OpenChart K b m) :
    (cfCFAerialSwapGaugeZeroNormalMatrix31 i x).det =
      (1/x.val (.inl (i,true)))*(cfCFAerialSwapGaugeMatrix31 i x).det := by
  rw [cfCFAerialSwapGaugeZeroNormalMatrix_block31,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_diagonal,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]

theorem cfCFAerialSwapGaugeZeroNormalMatrix_positive31 (i : Fin b) (x : OpenChart K b m) :
    0 < (cfCFAerialSwapGaugeZeroNormalMatrix31 i x).det := by
  have hp : 0 < x.val (.inl (i,true)) := x.property.1 i.succ
  rw [cfCFAerialSwapGaugeZeroNormalMatrix_det31]
  exact mul_pos (one_div_pos.mpr hp) (cfCFAerialSwapGaugeMatrix_positive31 i x)

#print axioms cfCFAerialSwapGaugeZeroNormalMatrix_det31
#print axioms cfCFAerialSwapGaugeZeroNormalMatrix_positive31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
