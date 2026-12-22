import HigherReconstruction.DiagonalBRTVLiteralEndOriginExactRead31

/-! The exact identity class of the original literal matrix table,
computed by the already isolated diagonal boundary detector. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open MvPowerSeries FormalDiagonalHessian PointRecovery.Morita
open DiagonalClasses (cycles exacts)
universe u
variable {k I : Type u} [Field k] {F : P k I} (Q : Z2.Label F)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 155000
private abbrev literalAtOriginTable31 (F : P k I) : Table.{u,u,u+1} k (Z2.Label F) :=
  (Z2.literal (algebraMap k (P k I)) F).dg
local notation "ℒ" => literalAtOriginTable31 F
local notation "D" => ((ℒ).hom Q Q)

private def literalOriginIdentityCycle31 : cycles D 0 := ⟨(ℒ).id Q,(ℒ).closed Q⟩

theorem literalEndIdentity_ne_zero_of_minimal_entries31
    (i : Q.down.size.idx) (hD : ∀ a b, constantCoeff (Q.down.D a b) = 0) :
    (ℒ).ident Q ≠ (0 : (ℒ).Hom Q Q 0) :=
  quotient_ne_zero_of_readOne31 (exacts D 0) (literalOriginIdentityCycle31 Q)
    (fun z : cycles D 0 => literalEndDiagonalOriginRead31 Q i z.val)
    (literalEndDiagonalOriginRead_exact31 Q i hD)
    (literalEndDiagonalOriginRead_id31 Q i)

#print axioms literalEndIdentity_ne_zero_of_minimal_entries31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
