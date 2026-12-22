import HigherReconstruction.DiagonalBRTVLiteralSignedRetractRows21
import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31
import HigherReconstruction.DiagonalBRTVFiniteClosedGradedRetract21

/-! Read the original native retract, not a replacement isomorphic to it.
The two closed equations and the actual degree minus one equation come
from the original literal Table differential and composition. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {F : A}
private abbrev literalSignedRowsTable21 (φ : k →+* A) (F : A) := (literal φ F).dg
local notation "L₀" => literalSignedRowsTable21 φ F
variable {Q T : Label F} {n : ℤ}

def literalClosedGradedRetractRows21 (r : (L₀).FiniteClosedGradedRetract21 Q T n) :
    LiteralSignedRetractRows21 A Q.down.size T.down.size :=
  ⟨Q.down.D,T.down.D,raw φ r.inc.val,raw φ r.proj.val,raw φ r.homotopy⟩

private theorem literalSignedRowsGrade21 {X Y : Label F} (n : ℤ)
    (x : ((L₀).hom X Y).X n) : raw φ x ∈ X.down.size.entries Y.down.size A n :=
  (literalMatrixToSlot31 φ X Y n x).property

private theorem literalSignedRowsClosed21 {X Y : Label F} {n : ℤ}
    (x : (L₀).ZMap X Y n) : Y.down.D * raw φ x.val - twist n (raw φ x.val * X.down.D) = 0 :=
  (entry_d φ x.val).symm.trans
    ((congrArg (raw φ (q:=X) (r:=Y) (n:=n+1)) x.property).trans
      (literalMatrixRaw_zero31 φ X Y (n+1)))

theorem literalClosedGradedRetractRows_valid21
    (r : (L₀).FiniteClosedGradedRetract21 Q T n) :
    (literalClosedGradedRetractRows21 φ r).Valid F n := by
  classical
  refine ⟨Q.down.odd,Q.down.square,T.down.odd,T.down.square,
    literalSignedRowsGrade21 φ n r.inc.val,literalSignedRowsGrade21 φ (-n) r.proj.val,
    literalSignedRowsGrade21 φ (-1) r.homotopy,literalSignedRowsClosed21 φ r.inc,
    literalSignedRowsClosed21 φ r.proj,?_⟩
  change Q.down.D * raw φ r.homotopy - twist (-1) (raw φ r.homotopy * Q.down.D) =
    raw φ r.proj.val * raw φ r.inc.val - 1
  calc
    _ = raw φ (((L₀).hom Q Q).d (-1) r.homotopy) := (entry_d φ r.homotopy).symm
    _ = raw φ ((L₀).m (neg_add_cancel n) r.proj.val r.inc.val - (L₀).id Q) :=
      congrArg (raw φ (q:=Q) (r:=Q) (n:=0)) r.equation
    _ = _ := by rw [literalMatrixRaw_sub31,entry_mul,entry_id]

#print axioms literalClosedGradedRetractRows21
#print axioms literalClosedGradedRetractRows_valid21
end HigherReconstruction.PointRecovery.Morita.Z2
end
