import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeNormalOrderedCornerProject21
import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCornerUnitMul21

/-! Exact identification of the range of the original ordered projection
with the original absorbing submodule in the very same relative quotient.
The fixed-point condition is x = e_i * x * e_j with the old marked vertices. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeNormalOrderedCornerRange_compression21 (i j : Slot.{0})
    (x : RelativeNormalBlockAlgebra21 S K) :
    x ∈ relativeNormalOrderedCornerRange21 S K (i,j) ↔
      x = relativeProjectedVertex21 S K i * x * relativeProjectedVertex21 S K j := by
  constructor
  · intro hx
    exact (relativeNormalOrderedCornerProject_hit21 S K hx).symm
  · intro hx
    exact LinearMap.mem_range.mpr ⟨x,hx.symm⟩

theorem relativeNormalOrderedCornerRange_eq_absorb21 (i j : Slot.{0}) :
    relativeNormalOrderedCornerRange21 S K (i,j) = relativeProjectedCorner21 S K i j := by
  apply Submodule.ext
  intro x
  rw [relativeNormalOrderedCornerRange_compression21, relativeProjectedCorner_mem21]
  let ei := relativeProjectedVertex21 S K i
  let ej := relativeProjectedVertex21 S K j
  have hi : ei * ei = ei := relativeProjectedVertex_square21 S K i
  have hj : ej * ej = ej := relativeProjectedVertex_square21 S K j
  change (x = ei * x * ej) ↔ (ei * x = x ∧ x * ej = x)
  constructor
  · intro h
    constructor
    · calc
        ei * x = ei * (ei * x * ej) := congrArg (fun z => ei * z) h
        _ = (ei * ei) * x * ej := by simp only [mul_assoc]
        _ = x := by rw [hi, ← h]
    · calc
        x * ej = (ei * x * ej) * ej := congrArg (fun z => z * ej) h
        _ = ei * x * (ej * ej) := by simp only [mul_assoc]
        _ = x := by rw [hj, ← h]
  · rintro ⟨hl,hr⟩
    rw [hl, hr]

#print axioms relativeNormalOrderedCornerRange_compression21
#print axioms relativeNormalOrderedCornerRange_eq_absorb21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
