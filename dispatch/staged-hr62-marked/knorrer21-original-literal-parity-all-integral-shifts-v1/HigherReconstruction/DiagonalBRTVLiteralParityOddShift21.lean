import HigherReconstruction.DiagonalBRTVLiteralParityClosedComposite21
import HigherReconstruction.DiagonalBRTVShiftFromClosedInversePair21
import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityCompose21

/-! At any odd integer degree, use the same actual signed
suspension (weight plus one, differential minus D), with the
already verified signed identity cycles regraded to n and -n.
Both actual degree-zero composites are retained. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f)
private abbrev literalOddOriginalShiftTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalOddOriginalShiftTable21 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem literalSameSignedSuspensionOddShift21 (n : ℤ) (hn : n%2=1) :
    (L₀).Shift S₀ Q₀ n := by
  have ep : n%2=(1:ℤ)%2 := by omega
  have en : (-n)%2=(-1:ℤ)%2 := by omega
  let a₁ := literalSuspendToIdentityCycle21 φ Q
  let b₁ := literalSuspendFromIdentityCycle21 φ Q
  let a : (L₀).ZMap S₀ Q₀ n := literalClosedParityRegrade21 φ ep a₁
  let b : (L₀).ZMap Q₀ S₀ (-n) := literalClosedParityRegrade21 φ en b₁
  have hs : (L₀).zcomp (neg_add_cancel n) b a = (⟨(L₀).id S₀,(L₀).closed S₀⟩ : (L₀).ZMap S₀ S₀ 0) :=
    (literalClosedParityRegrade_zcompSameTotal21 φ (neg_add_cancel (1:ℤ)) (neg_add_cancel n) en ep b₁ a₁).trans
      (literalSuspendIdentityCompAtSuspended21 φ Q)
  have hq : (L₀).zcomp (add_neg_cancel n) a b = (⟨(L₀).id Q₀,(L₀).closed Q₀⟩ : (L₀).ZMap Q₀ Q₀ 0) :=
    (literalClosedParityRegrade_zcompSameTotal21 φ (add_neg_cancel (1:ℤ)) (add_neg_cancel n) ep en a₁ b₁).trans
      (literalSuspendIdentityCompAtOriginal21 φ Q)
  exact Table.shift_of_closedInversePair21 (L₀) (X := Q₀) (Y := S₀) n a b hs hq

#print axioms literalSameSignedSuspensionOddShift21
end HigherReconstruction.PointRecovery.Morita.Z2
end
