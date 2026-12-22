import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedCorner21

/-! The identities and typed multiplication of the existing absorbing
corners use the old projected vertex and the literal product in the same
relative quotient. The indices (i,j) mean morphisms j → i. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows

variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

theorem relativeProjectedVertex_square21 (i : Slot.{0}) :
    relativeProjectedVertex21 S K i * relativeProjectedVertex21 S K i =
      relativeProjectedVertex21 S K i := by
  unfold relativeProjectedVertex21 relativeProjectedJ21
  rw [← map_mul]
  exact relativeNormalBlockMk_rel21 S K (.vertex i)

theorem relativeProjectedVertex_mem_ownCorner21 (i : Slot.{0}) :
    relativeProjectedVertex21 S K i ∈ relativeProjectedCorner21 S K i i :=
  (relativeProjectedCorner_mem21 S K i i _).2
    ⟨relativeProjectedVertex_square21 S K i, relativeProjectedVertex_square21 S K i⟩

theorem relativeProjectedCorner_mulOrdered21 {i j r : Slot.{0}} {x y : RelativeNormalBlockAlgebra21 S K}
    (hx : x ∈ relativeProjectedCorner21 S K i j) (hy : y ∈ relativeProjectedCorner21 S K j r) :
    x * y ∈ relativeProjectedCorner21 S K i r := by
  have hl := ((relativeProjectedCorner_mem21 S K i j x).1 hx).1
  have hr := ((relativeProjectedCorner_mem21 S K j r y).1 hy).2
  exact (relativeProjectedCorner_mem21 S K i r _).2
    ⟨by rw [← mul_assoc, hl], by rw [mul_assoc, hr]⟩

#print axioms relativeProjectedVertex_square21
#print axioms relativeProjectedVertex_mem_ownCorner21
#print axioms relativeProjectedCorner_mulOrdered21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
