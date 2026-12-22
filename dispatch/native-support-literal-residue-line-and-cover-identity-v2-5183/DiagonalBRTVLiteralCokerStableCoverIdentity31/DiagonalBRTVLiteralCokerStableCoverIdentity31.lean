import HigherReconstruction.DiagonalBRTVLiteralEntryCokerStableClassRead31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31
import HigherReconstruction.HHPeriodClosed

/-! The same actual literal H⁰ unit is exactly the identity in the
existing finite free-cover quotient of the same Coker. Nonzero
therefore transfers without any alternate stable end model. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open FormalDiagonalHessian PointRecovery PointRecovery.Morita
open DiagonalClasses (cls)
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
  {F : P k I} (s : Fibre k R F)
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 150000
private abbrev identityCoverLiteralTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => identityCoverLiteralTable31 k F
local notation "φ" => algebraMap k (P k I)

omit [Fintype I] in
theorem actualLiteralCoker_coverIdentity_read31 (Q : Z2.Label F) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).freePart.mkQ
      (s.onLiteralClosedCoker31 (Z2.literalClosedOne31 φ Q)) =
    (s.actualLiteralEntryCokEvenCover31 Q.down).identity := by
  simp only [s.onLiteralClosedCoker_one31,HigherReconstruction.Periodic.Support.Cover.identity]

theorem actualLiteralCoker_coverIdentity_ne_zero31 (Q : Z2.Label F) (a : Affine F)
    (h : (ℒ).ident Q ≠ (0 : (ℒ).Hom Q Q 0)) :
    (s.actualLiteralEntryCokEvenCover31 Q.down).identity ≠ 0 := by
  intro hz
  let C := s.actualLiteralEntryCokEvenCover31 Q.down
  let one : (ℒ).ZMap Q Q 0 := Z2.literalClosedOne31 φ Q
  let z : (ℒ).ZMap Q Q 0 := 0
  have h₁ : C.freePart.mkQ (s.onLiteralClosedCoker31 one) = 0 :=
    (actualLiteralCoker_coverIdentity_read31 k s Q).trans hz
  have hz' : s.onLiteralClosedCoker31 z = 0 := by
    simpa only [z,sub_self] using
      s.onLiteralClosedCoker_sub31 (0 : (ℒ).ZMap Q Q 0) (0 : (ℒ).ZMap Q Q 0)
  have h₂ : C.freePart.mkQ (s.onLiteralClosedCoker31 z) = 0 := by rw [hz',map_zero]
  have e := (s.actualLiteralCokerEndClass_coverQuotient31 one z a.nonzerodivisor).mpr
    (h₁.trans h₂.symm)
  have h₀ : Table.degreeZero z = (0 : (ℒ).Hom Q Q 0) := map_zero (cls ((ℒ).hom Q Q) 0)
  exact h (e.trans h₀)

#print axioms actualLiteralCoker_coverIdentity_read31
#print axioms actualLiteralCoker_coverIdentity_ne_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
