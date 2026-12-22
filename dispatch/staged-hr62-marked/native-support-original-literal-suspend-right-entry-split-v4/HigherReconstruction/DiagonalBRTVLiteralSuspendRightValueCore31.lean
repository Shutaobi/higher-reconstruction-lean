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
  let x' : U.down.size.entries Q.size A (p+1) := literalMatrixToSlot31 φ U (Q₀) (p+1) x
  let y : U.down.size.entries (Factor.literalSuspendShape31 Q) A p :=
    literalSuspendRightOnSlots31 U.down Q p x'
  literalMatrixFromSlot31 φ U (Q₁) p y

#print axioms literalSuspendRightValue31

theorem literalSuspendRightValue_raw31 (p : ℤ) (x : ((literal φ f).dg.hom U (Q₀)).X (p+1)) :
    raw φ (q:=U) (r:=Q₁) (n:=p) (literalSuspendRightValue31 φ U Q p x) =
      raw φ (q:=U) (r:=Q₀) (n:=p+1) x := by
  let x' : U.down.size.entries Q.size A (p+1) := literalMatrixToSlot31 φ U (Q₀) (p+1) x
  let y : U.down.size.entries (Factor.literalSuspendShape31 Q) A p :=
    literalSuspendRightOnSlots31 U.down Q p x'
  calc
    _ = y.val := literalMatrixFromSlot_raw31 φ U (Q₁) p y
    _ = x'.val := literalSuspendRightOnSlots_val31 U.down Q p x'
    _ = _ := literalMatrixToSlot_val31 φ U (Q₀) (p+1) x

#print axioms literalSuspendRightValue_raw31
end HigherReconstruction.PointRecovery.Morita.Z2
end
