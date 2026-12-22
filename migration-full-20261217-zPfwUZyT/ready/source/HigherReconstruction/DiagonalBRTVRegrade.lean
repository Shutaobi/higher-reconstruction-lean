import HigherReconstruction.DiagonalBRTVExact
import HigherReconstruction.DiagonalBRTVIso
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 100000


open DiagonalTriangle
set_option maxRecDepth 3600

namespace Slice
variable {A : Type v} [CommRing A] {p : Periodic A} (φ : k →+* A)
    {U V X Y Z T : Probe A p}
open ConeTransport

/-- X is a signed desuspension of the first block U. Keep both
orientations of a shift, without identifying two shifts strictly. -/
structure Regrade (X U : Probe A p) where
  g : X.space ≃ₗ[Periodic A] U.space
  part : ∀ m x, x ∈ X.obj.part m ↔ g x ∈ U.obj.part (m + -1)
  anti : ∀ x, U.obj.D (g x) = -g (X.obj.D x)

namespace Regrade
variable (r : Regrade X U)

def down (U : Probe A p) : Regrade (U.shift (-1)) U where
  g := LinearEquiv.refl _ _
  part _ _ := Iff.rfl
  anti x := by
    change U.obj.D x = - ((twist (-1) U.obj.D) x)
    rw [DiagonalDual.twist_apply,twist,if_neg (by decide),neg_neg]

def up (X : Probe A p) : Regrade X (X.shift 1) where
  g := LinearEquiv.refl _ _
  part m x := by
    change _ ↔ x ∈ X.obj.part (m + -1 + 1)
    rw [show m + -1 + 1=m by omega]
  anti x := by
    change (twist 1 X.obj.D) x = -X.obj.D x
    rw [DiagonalDual.twist_apply,twist,if_neg (by decide)]

theorem undo (m : ℤ) (u : U.space) (h : u ∈ U.obj.part m) :
    r.g.symm u ∈ X.obj.part (m+1) := by
  rw [r.part,r.g.apply_symm_apply,show m+1+ -1=m by omega]
  exact h

#print axioms down
#print axioms up
#print axioms undo
end Regrade

end Slice
end HigherReconstruction.PointRecovery.Morita
end
