import HigherReconstruction.DiagonalBRTVLiteralCOSRelativeProjectedBlock21

/-! The actual (i,j) linear corner of the already defined ordinary
relative quotient. Membership is precisely absorption by its own two
existing projected vertex units, not a chosen graded replacement. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open PointRecovery.Morita PointRecovery.Morita.ShiftRows
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {D : Category.{0,0,1} k} {E T : D.Obj}
    (S : ShiftRows D E T) (K : Type) [Field K]

def relativeProjectedCorner21 (i j : Slot.{0}) : Submodule K (RelativeNormalBlockAlgebra21 S K) where
  carrier := {z | relativeProjectedVertex21 S K i * z = z ∧ z * relativeProjectedVertex21 S K j = z}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by rw [mul_add,hx.1,hy.1], by rw [add_mul,hx.2,hy.2]⟩
  smul_mem' := by
    intro s z hz
    exact ⟨by rw [mul_smul_comm,hz.1], by rw [smul_mul_assoc,hz.2]⟩

theorem relativeProjectedCorner_mem21 (i j : Slot.{0}) (z : RelativeNormalBlockAlgebra21 S K) :
    z ∈ relativeProjectedCorner21 S K i j ↔
      relativeProjectedVertex21 S K i * z = z ∧ z * relativeProjectedVertex21 S K j = z :=
  Iff.rfl

theorem relativeProjectedJ_corner21 {i j : Slot.{0}}
    {w : List (Sigma (relativeRawDegreeIndex21 S))}
    (hp : S.matrixIncidence.Path i j (w.map (relativeRawLabelEquiv21 S).symm)) :
    relativeProjectedJ21 S K w ∈ relativeProjectedCorner21 S K i j :=
  (relativeProjectedCorner_mem21 S K i j _).2
    ⟨relativeProjectedJ_left21 S K hp,relativeProjectedJ_right21 S K hp⟩

theorem relativeProjectedCorner_listSum21 (i j : Slot.{0})
    (l : List (RelativeNormalBlockAlgebra21 S K))
    (h : ∀ z ∈ l, z ∈ relativeProjectedCorner21 S K i j) :
    l.sum ∈ relativeProjectedCorner21 S K i j := by
  induction l with
  | nil => exact Submodule.zero_mem _
  | cons a l ih =>
    exact Submodule.add_mem _ (h a (List.mem_cons_self ..))
      (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

#print axioms relativeProjectedCorner_mem21
#print axioms relativeProjectedJ_corner21
#print axioms relativeProjectedCorner_listSum21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
