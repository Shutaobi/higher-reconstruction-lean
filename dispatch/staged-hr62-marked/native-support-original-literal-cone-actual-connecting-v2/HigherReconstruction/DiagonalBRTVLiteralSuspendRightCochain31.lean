import HigherReconstruction.DiagonalBRTVLiteralSuspendFactor31
import HigherReconstruction.DiagonalBRTVEntryFormula

/-! Actual strict cochains into the literal suspended target use
the same raw matrix in degree one lower. Its differential is
minus the original one, with the target sign and parity fixed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A} (U : Label f) (Q : Factor A f)
private abbrev literalSuspRightCochainTable31 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalSuspRightCochainTable31 φ f
local notation "Q₀" => (ULift.up Q : Label f)
local notation "Q₁" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def literalSuspendRightValue31 (p : ℤ) (x : ((L₀).hom U (Q₀)).X (p+1)) :
    ((L₀).hom U (Q₁)).X p := by
  refine ⟨raw φ x,?_⟩
  apply (U.down.size.parity (Factor.literalSuspendShape31 Q) A _ p).mpr
  intro i j h
  apply (U.down.size.parity Q.size A _ (p+1)).mp x.property i j
  change (p+(Q.size.w i+1))%2 ≠ U.down.size.w j%2 at h
  omega

theorem literalSuspendRightValue_raw31 (p : ℤ) (x : ((L₀).hom U (Q₀)).X (p+1)) :
    raw φ (literalSuspendRightValue31 φ U Q p x)=raw φ x := rfl

theorem literalSuspendRightValue_sub31 (p : ℤ)
    (x y : ((L₀).hom U (Q₀)).X (p+1)) :
    literalSuspendRightValue31 φ U Q p (x-y) =
      literalSuspendRightValue31 φ U Q p x - literalSuspendRightValue31 φ U Q p y :=
  Subtype.ext rfl

theorem literalSuspendRightValue_d31 (p : ℤ) (x : ((L₀).hom U (Q₀)).X (p+1)) :
    ((L₀).hom U (Q₁)).d p (literalSuspendRightValue31 φ U Q p x) =
      -(literalSuspendRightValue31 φ U Q (p+1) (((L₀).hom U (Q₀)).d (p+1) x)) := by
  apply Subtype.ext
  change raw φ (((L₀).hom U (Q₁)).d p (literalSuspendRightValue31 φ U Q p x)) =
    -(raw φ (((L₀).hom U (Q₀)).d (p+1) x))
  rw [entry_d,entry_d]
  change (-Q.D)*raw φ x - twist p (raw φ x * U.down.D) =
    -(Q.D*raw φ x - twist (p+1) (raw φ x * U.down.D))
  rw [Matrix.neg_mul,twist_succ p (raw φ x * U.down.D),sub_neg_eq_add]
  abel

def literalSuspendRightCycle31 (p : ℤ) (x : (L₀).ZMap U (Q₀) (p+1)) :
    (L₀).ZMap U (Q₁) p := by
  refine ⟨literalSuspendRightValue31 φ U Q p x.val,?_⟩
  rw [literalSuspendRightValue_d31 φ U Q p x.val,
    show ((L₀).hom U (Q₀)).d (p+1) x.val = 0 from x.property]
  change -(0 : ((L₀).hom U (Q₁)).X (p+1)) = 0
  exact neg_zero

#print axioms literalSuspendRightValue_raw31
#print axioms literalSuspendRightValue_sub31
#print axioms literalSuspendRightValue_d31
#print axioms literalSuspendRightCycle31
end HigherReconstruction.PointRecovery.Morita.Z2
end
