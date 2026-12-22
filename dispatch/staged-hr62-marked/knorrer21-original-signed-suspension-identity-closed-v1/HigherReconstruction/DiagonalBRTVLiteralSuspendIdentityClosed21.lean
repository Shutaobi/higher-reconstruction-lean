import HigherReconstruction.DiagonalBRTVLiteralSuspendIdentityEntries21
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! The same unchanged identity matrix is a closed degree +1
arrow from the original signed suspension and a closed degree −1
arrow to it. Both signs are checked in the original literal dg
differential; neither cohomological inverse is asserted here. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
variable (Q : Factor A f)
private abbrev literalOddIdentityTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalOddIdentityTable21 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "S₀" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 155000

open scoped Classical in
def literalSuspendToIdentityCochain21 : ((L₀).hom S₀ Q₀).X 1 :=
  ⟨(1 : Matrix Q.size.idx Q.size.idx A),Factor.literalSuspendIdentityToEntries21 Q⟩

open scoped Classical in
def literalSuspendFromIdentityCochain21 : ((L₀).hom Q₀ S₀).X (-1) :=
  ⟨(1 : Matrix Q.size.idx Q.size.idx A),Factor.literalSuspendIdentityFromEntries21 Q⟩

open scoped Classical in
theorem literalSuspendToIdentityClosed21 :
    ((L₀).hom S₀ Q₀).d 1 (literalSuspendToIdentityCochain21 φ Q) = 0 := by
  apply Subtype.ext
  change raw φ (((L₀).hom S₀ Q₀).d 1 (literalSuspendToIdentityCochain21 φ Q)) =
    (0 : Matrix Q.size.idx Q.size.idx A)
  rw [entry_d]
  change Q.D * (1 : Matrix Q.size.idx Q.size.idx A) -
    twist (1:ℤ) ((1 : Matrix Q.size.idx Q.size.idx A) * (-Q.D)) = 0
  have hs : twist (1:ℤ) (-Q.D) = Q.D := by simp [twist]
  rw [Matrix.mul_one,Matrix.one_mul,hs,sub_self]

open scoped Classical in
theorem literalSuspendFromIdentityClosed21 :
    ((L₀).hom Q₀ S₀).d (-1) (literalSuspendFromIdentityCochain21 φ Q) = 0 := by
  apply Subtype.ext
  change raw φ (((L₀).hom Q₀ S₀).d (-1) (literalSuspendFromIdentityCochain21 φ Q)) =
    (0 : Matrix Q.size.idx Q.size.idx A)
  rw [entry_d]
  change (-Q.D) * (1 : Matrix Q.size.idx Q.size.idx A) -
    twist (-1:ℤ) ((1 : Matrix Q.size.idx Q.size.idx A) * Q.D) = 0
  have hs : twist (-1:ℤ) Q.D = -Q.D := by simp [twist]
  rw [Matrix.mul_one,Matrix.one_mul,hs,sub_self]

def literalSuspendToIdentityCycle21 : (L₀).ZMap S₀ Q₀ 1 :=
  ⟨literalSuspendToIdentityCochain21 φ Q,literalSuspendToIdentityClosed21 φ Q⟩

def literalSuspendFromIdentityCycle21 : (L₀).ZMap Q₀ S₀ (-1) :=
  ⟨literalSuspendFromIdentityCochain21 φ Q,literalSuspendFromIdentityClosed21 φ Q⟩

open scoped Classical in
theorem literalSuspendToIdentityCycle_raw21 :
    raw φ (literalSuspendToIdentityCycle21 φ Q).val =
      (1 : Matrix Q.size.idx Q.size.idx A) := rfl

open scoped Classical in
theorem literalSuspendFromIdentityCycle_raw21 :
    raw φ (literalSuspendFromIdentityCycle21 φ Q).val =
      (1 : Matrix Q.size.idx Q.size.idx A) := rfl

#print axioms literalSuspendToIdentityClosed21
#print axioms literalSuspendFromIdentityClosed21
#print axioms literalSuspendToIdentityCycle_raw21
#print axioms literalSuspendFromIdentityCycle_raw21
end HigherReconstruction.PointRecovery.Morita.Z2
end
