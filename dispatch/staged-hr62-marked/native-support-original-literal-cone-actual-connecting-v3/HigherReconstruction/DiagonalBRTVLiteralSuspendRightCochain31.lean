import HigherReconstruction.DiagonalBRTVLiteralSuspendRightEntry31

/-! Actual strict cochains into the signed literal suspension
carry the negative of the original differential in the shifted
degree. The proof reads both differentials on the known original
literal coordinate carrier. -/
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

theorem literalSuspendRightValue_d31 (p : ℤ) (x : ((L₀).hom U (Q₀)).X (p+1)) :
    ((L₀).hom U (Q₁)).d p (literalSuspendRightValue31 φ U Q p x) =
      -(literalSuspendRightValue31 φ U Q (p+1) (((L₀).hom U (Q₀)).d (p+1) x)) := by
  apply literalMatrixRaw_injective31 φ U (Q₁) (p+1)
  simp only [literalMatrixRaw_neg31,literalSuspendRightValue_raw31,entry_d]
  let z : Matrix Q.size.idx U.down.size.idx A := raw φ (q:=U) (r:=Q₀) (n:=p+1) x
  change (-Q.D)*z - twist p (z*U.down.D) =
    -(Q.D*z - twist (p+1) (z*U.down.D))
  rw [Matrix.neg_mul,twist_succ p (z*U.down.D),sub_neg_eq_add]
  abel

def literalSuspendRightCycle31 (p : ℤ) (x : (L₀).ZMap U (Q₀) (p+1)) :
    (L₀).ZMap U (Q₁) p := by
  refine ⟨literalSuspendRightValue31 φ U Q p x.val,?_⟩
  rw [literalSuspendRightValue_d31 φ U Q p x.val,
    show ((L₀).hom U (Q₀)).d (p+1) x.val = 0 from x.property,
    literalSuspendRightValue_zero31,neg_zero]

#print axioms literalSuspendRightValue_d31
#print axioms literalSuspendRightCycle31
end HigherReconstruction.PointRecovery.Morita.Z2
end
