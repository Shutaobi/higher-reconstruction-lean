import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityClosed21

/-! Postcompose an actual original degree-(0+1) closed arrow into
Q by the genuine degree-minus-one identity into its signed
suspension. The resulting closed degree-zero arrow keeps the
original raw matrix. The class formula uses these same arrows. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalClasses (cls)
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f) (U : Label f)
private abbrev literalSignedPostTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalSignedPostTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

theorem literalSignedSuspensionPostDegree31 : (-1:ℤ)+(0+1)=0 := by decide

def literalPostcomposeSignedSuspension31 (z : (L₀).ZMap U Q₀ (0+1)) :
    (L₀).ZMap U S₀ 0 :=
  (L₀).zcomp literalSignedSuspensionPostDegree31 (literalSuspendFromIdentityCycle21 φ Q) z

theorem literalPostcomposeSignedSuspension_raw31 (z : (L₀).ZMap U Q₀ (0+1)) :
    raw φ (literalPostcomposeSignedSuspension31 φ Q U z).val = raw φ z.val := by
  classical
  change raw φ ((L₀).m literalSignedSuspensionPostDegree31
    (literalSuspendFromIdentityCycle21 φ Q).val z.val) = raw φ z.val
  rw [entry_mul,literalSuspendFromIdentityCycle_raw21,Matrix.one_mul]

theorem literalPostcomposeSignedSuspension_class31 (z : (L₀).ZMap U Q₀ (0+1)) :
    (L₀).comp literalSignedSuspensionPostDegree31
      (cls ((L₀).hom Q₀ S₀) (-1) (literalSuspendFromIdentityCycle21 φ Q))
      (cls ((L₀).hom U Q₀) (0+1) z) =
    cls ((L₀).hom U S₀) 0 (literalPostcomposeSignedSuspension31 φ Q U z) :=
  (L₀).comp_cls literalSignedSuspensionPostDegree31 (literalSuspendFromIdentityCycle21 φ Q) z

#print axioms literalPostcomposeSignedSuspension31
#print axioms literalPostcomposeSignedSuspension_raw31
#print axioms literalPostcomposeSignedSuspension_class31
end HigherReconstruction.PointRecovery.Morita.Z2
end
