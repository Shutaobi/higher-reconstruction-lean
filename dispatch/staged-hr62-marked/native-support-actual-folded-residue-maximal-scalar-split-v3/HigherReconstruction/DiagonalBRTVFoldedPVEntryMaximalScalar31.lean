import HigherReconstruction.DiagonalBRTVLiterallyFoldedPV31

/-! The exact folded original point has an actual PV arrow to R/m.
A maximal-ideal scalar annihilates that arrow by original R-linearity.
Its identity class is therefore annihilated in the very same native
SY model, by cancellation of the checked invertible PV. Nothing
here asserts that the identity class is nonzero. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory PointRecovery PointRecovery.Morita
open MvPowerSeries FormalDiagonalHessian DiagonalMixed
universe u
variable (k : Type u) [Field k] {I R : Type u} [CommRing R] [Algebra k R]
  [IsLocalRing R] [Fintype I] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2)
variable (hb : Splits F b)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
local notation "X" => s.entryCok (Z2.fold (point hb))

theorem foldedPVEntry_comp_maximalScalar31 {r : R} (hr : r ∈ IsLocalRing.maximalIdeal R) :
    (s.foldedPVEntryArrow31 h hb).comp (r • (LinearMap.id : (X).M →ₗ[R] (X).M)) = 0 := by
  ext x
  change (s.foldedPVEntryArrow31 h hb) (r • x) = 0
  rw [map_smul]
  let J := IsLocalRing.maximalIdeal R
  let z : R ⧸ J := (s.foldedPVEntryArrow31 h hb) x
  obtain ⟨w,hw⟩ := Ideal.Quotient.mk_surjective z
  change r • z = 0
  rw [← hw]
  change Ideal.Quotient.mk J (r*w) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (J.mul_mem_right w hr)

#print axioms foldedPVEntry_comp_maximalScalar31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
