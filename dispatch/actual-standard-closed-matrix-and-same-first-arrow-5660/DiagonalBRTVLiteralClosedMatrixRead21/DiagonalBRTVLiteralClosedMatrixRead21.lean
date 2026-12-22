import HigherReconstruction.DiagonalBRTVLiteralMatrixSlot31

/-! Read an arbitrary actual closed degree-zero arrow as its very
same graded matrix. Rebuilding the literal slot does not change it;
the original closed equation is the raw curvature commutation. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe u v
variable {k : Type u} [Field k] {A : Type v} [CommRing A] (φ : k →+* A) {f : A}
private abbrev literalClosedReadTable21 (φ : k →+* A) (f : A) := (literal φ f).dg
local notation "L₀" => literalClosedReadTable21 φ f
variable {Q T : Label f}

def literalClosedMatrix21 (x : (L₀).ZMap Q T 0) :
    Matrix T.down.size.idx Q.down.size.idx A :=
  (literalMatrixToSlot31 φ Q T 0 x.val).val

theorem literalClosedMatrix_mem21 (x : (L₀).ZMap Q T 0) :
    literalClosedMatrix21 φ x ∈ Q.down.size.entries T.down.size A 0 :=
  (literalMatrixToSlot31 φ Q T 0 x.val).property

theorem literalClosedMatrix_raw21 (x : (L₀).ZMap Q T 0) :
    literalClosedMatrix21 φ x = raw φ (q:=Q) (r:=T) (n:=0) x.val :=
  literalMatrixToSlot_val31 φ Q T 0 x.val

theorem literalClosedMatrix_comm21 (x : (L₀).ZMap Q T 0) :
    T.down.D * literalClosedMatrix21 φ x = literalClosedMatrix21 φ x * Q.down.D := by
  have hx : ((L₀).hom Q T).d 0 x.val = 0 := x.property
  have h : raw φ (q:=Q) (r:=T) (n:=0+1) (((L₀).hom Q T).d 0 x.val) = 0 :=
    (congrArg (raw φ (q:=Q) (r:=T) (n:=0+1)) hx).trans (literalMatrixRaw_zero31 φ Q T (0+1))
  rw [entry_d] at h
  rw [literalClosedMatrix_raw21]
  exact sub_eq_zero.mp (by simpa [twist] using h)

theorem literalClosedMatrix_value21 (x : (L₀).ZMap Q T 0) :
    literalMatrixFromSlot31 φ Q T 0 ⟨literalClosedMatrix21 φ x,literalClosedMatrix_mem21 φ x⟩ = x.val := by
  apply literalMatrixRaw_injective31 φ Q T 0
  exact (literalMatrixFromSlot_raw31 φ Q T 0 _).trans (literalClosedMatrix_raw21 φ x)

#print axioms literalClosedMatrix_mem21
#print axioms literalClosedMatrix_comm21
#print axioms literalClosedMatrix_value21
end HigherReconstruction.PointRecovery.Morita.Z2
end
