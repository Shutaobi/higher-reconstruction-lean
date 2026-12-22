import HigherReconstruction.DiagonalBRTVNativeTestPeriodicHull21
import HigherReconstruction.DiagonalBRTVNativeTestPeriodicFiniteEnd21
import HigherReconstruction.DiagonalBRTVActualLiteralPeriodicSupportCut31

/-! The finite-End0 criterion on the actual literal MF enhancement,
with the literal folded point. The Takahashi order input is only on
its native Test periodic Cat and the same actual Coker modules. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian DiagonalMixed PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] {F : P k I} {b : I → P k I}
variable (s : Fibre k R F) (a : Affine F)
variable (h : F ∈ IsLocalRing.maximalIdeal (P k I)^2) (hb : Splits F b)
private abbrev literalNativeTestFiniteTable21 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalNativeTestFiniteTable21 k F

include h in
theorem actualLiteralNativeTestFiniteHull21
    (t : (s.actualLiteralEntryCokerRep31).Takahashi (actualNativeTestPeriodicCat31 (ℒ)))
    (hEq : (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence) (hF : F ≠ 0)
    (Q : Z2.Label F) :
    (ℒ).Hull (ULift.up (Z2.fold (point hb))) Q ↔ FiniteDimensional k ((ℒ).Hom Q Q 0) := by
  letI := s.residue_finite h
  exact (nativeTestPeriodicHull_iff_thick21 (ℒ) _ Q).trans
    ((actualLiteralPeriodicSupportCut31 k s a h hb (actualNativeTestHGradedDist31 (ℒ))
      t hEq hF Q).symm.trans (nativeTestPeriodicFiniteEnd21 (ℒ) Q))

#print axioms actualLiteralNativeTestFiniteHull21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
