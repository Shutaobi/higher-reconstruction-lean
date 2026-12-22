import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityClosed21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! In the original literal table the two signed suspension identity
cycles compose in both orders to the actual closed identity. The first
product uses degree (-1)+1=0 and the second uses 1+(-1)=0, so the
shifted and unshifted endpoint types are not identified. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f)
private abbrev literalOddIdentityComposeTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalOddIdentityComposeTable21 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 155000

theorem literalSuspendIdentityCompAtSuspended21 :
    (L₀).zcomp (neg_add_cancel (1:ℤ))
      (literalSuspendFromIdentityCycle21 φ Q) (literalSuspendToIdentityCycle21 φ Q) =
      (⟨(L₀).id S₀,(L₀).closed S₀⟩ : (L₀).ZMap S₀ S₀ 0) := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change raw φ ((L₀).m (neg_add_cancel (1:ℤ))
    (literalSuspendFromIdentityCycle21 φ Q).val (literalSuspendToIdentityCycle21 φ Q).val) =
      raw φ ((L₀).id S₀)
  rw [entry_mul,literalSuspendFromIdentityCycle_raw21,
    literalSuspendToIdentityCycle_raw21,entry_id,Matrix.one_mul]

theorem literalSuspendIdentityCompAtOriginal21 :
    (L₀).zcomp (add_neg_cancel (1:ℤ))
      (literalSuspendToIdentityCycle21 φ Q) (literalSuspendFromIdentityCycle21 φ Q) =
      (⟨(L₀).id Q₀,(L₀).closed Q₀⟩ : (L₀).ZMap Q₀ Q₀ 0) := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  change raw φ ((L₀).m (add_neg_cancel (1:ℤ))
    (literalSuspendToIdentityCycle21 φ Q).val (literalSuspendFromIdentityCycle21 φ Q).val) =
      raw φ ((L₀).id Q₀)
  rw [entry_mul,literalSuspendToIdentityCycle_raw21,
    literalSuspendFromIdentityCycle_raw21,entry_id,Matrix.one_mul]

#print axioms literalSuspendIdentityCompAtSuspended21
#print axioms literalSuspendIdentityCompAtOriginal21
end HigherReconstruction.PointRecovery.Morita.Z2
end
