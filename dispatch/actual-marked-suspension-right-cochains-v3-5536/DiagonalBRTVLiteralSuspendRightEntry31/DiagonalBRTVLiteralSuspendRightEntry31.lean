import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31
import HigherReconstruction.DiagonalBRTVLiteralSuspendRightPureSlot31

/-! Assemble the genuine original cochain value using both fixed
literal slots, after the matrix parity proof is separately closed. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A]
variable (φ : k →+* A) {f : A} (U : Label f) (Q : Factor A f)
local notation "Q₀" => (ULift.up Q : Label f)
local notation "Q₁" => (ULift.up (Factor.literalSuspendFactor31 Q) : Label f)

def literalSuspendRightValue31 (p : ℤ) (x : ((literal φ f).dg.hom U (Q₀)).X (p+1)) :
    ((literal φ f).dg.hom U (Q₁)).X p :=
  literalMatrixFromSlot31 φ U (Q₁) p
    (literalSuspendRightOnSlots31 U.down Q p (literalMatrixToSlot31 φ U (Q₀) (p+1) x))

theorem literalSuspendRightValue_raw31 (p : ℤ) (x : ((literal φ f).dg.hom U (Q₀)).X (p+1)) :
    raw φ (q:=U) (r:=Q₁) (n:=p) (literalSuspendRightValue31 φ U Q p x) =
      raw φ (q:=U) (r:=Q₀) (n:=p+1) x := by
  rw [literalSuspendRightValue31,literalMatrixFromSlot_raw31,
    literalSuspendRightOnSlots_val31,literalMatrixToSlot_val31]

theorem literalSuspendRightValue_sub31 (p : ℤ)
    (x y : ((literal φ f).dg.hom U (Q₀)).X (p+1)) :
    literalSuspendRightValue31 φ U Q p (x-y) =
      literalSuspendRightValue31 φ U Q p x - literalSuspendRightValue31 φ U Q p y := by
  apply literalMatrixRaw_injective31 φ U (Q₁) p
  simp only [literalMatrixRaw_sub31,literalSuspendRightValue_raw31]

theorem literalSuspendRightValue_zero31 (p : ℤ) :
    literalSuspendRightValue31 φ U Q p 0=0 := by
  apply literalMatrixRaw_injective31 φ U (Q₁) p
  simp only [literalSuspendRightValue_raw31,literalMatrixRaw_zero31]

#print axioms literalSuspendRightValue_raw31
#print axioms literalSuspendRightValue_sub31
#print axioms literalSuspendRightValue_zero31
end HigherReconstruction.PointRecovery.Morita.Z2
end
