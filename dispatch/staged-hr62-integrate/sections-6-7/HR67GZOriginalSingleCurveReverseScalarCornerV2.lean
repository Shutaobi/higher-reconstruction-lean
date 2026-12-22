import HigherReconstruction.HR67GZOriginalVertexScalarFirstLetter
import HigherReconstruction.HR67GZOriginalFullPathAugmentationIdeal

/-! Test the actual reverse-letter atom of the original single-curve
Ginzburg alphabet. It has zero scalar augmentation and unit coefficient
in its opposite endpoint block. This is a native coordinate test, not an
identification of a separate cyclic pairing or of the chosen Raw map. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg PCTensor Literal
open scoped Classical
variable {k J : Type} [Field k] (q : GradedQuiver (Option Unit) J)
attribute [local instance] originalFullPathRingInst originalFullPathAlgebraInst

local notation "Γq" => (PCDual.GZ.gamma q)

theorem originalSingleCurveReverse_atom_augment (a : J) :
    originalFullPathAugment (k:=k) Γq
      (Literal.atom (q:=Γq) (q.dst a) [PCDual.GZ.reverse a]) = 0 := by
  funext i
  change originalFullPathAugmentRead Γq
      (Literal.atom (q:=Γq) (q.dst a) [PCDual.GZ.reverse a]) i = 0
  rw [originalFullPathAugmentRead_eval]
  unfold Literal.atom
  exact if_neg (fun h => List.noConfusion h.2)

theorem originalSingleCurveReverse_atom_firstLetter (a : J) :
    originalNativeLengthOneProjection Γq
      (Literal.atom (k:=k) (q:=Γq) (q.dst a) [PCDual.GZ.reverse a]) (PCDual.GZ.reverse a) = 1 := by
  change (Literal.atom (k:=k) (q:=Γq) (q.dst a) [PCDual.GZ.reverse a])
    (originalLengthOneWord Γq (PCDual.GZ.reverse a)).val = 1
  unfold Literal.atom
  exact if_pos ⟨rfl, rfl⟩

theorem originalSingleCurveReverse_atom_oppositeCorner_unit (a : J) :
    originalNativeLengthOneProjection Γq
      (prod
        (prod (chart.values (originalNativeVertexScalarSection Γq (Pi.single (q.dst a) (1 : k))))
          (Literal.atom (q:=Γq) (q.dst a) [PCDual.GZ.reverse a]))
        (chart.values (originalNativeVertexScalarSection Γq (Pi.single (q.src a) (1 : k)))))
      (PCDual.GZ.reverse a) = 1 := by
  rw [originalNativeVertexScalarSection_lengthOne_sandwich, originalSingleCurveReverse_atom_firstLetter]
  change (Pi.single (q.dst a) (1 : k) : Option Unit → k) (q.dst a) * 1 *
    (Pi.single (q.src a) (1 : k) : Option Unit → k) (q.src a) = 1
  simp

#print axioms originalSingleCurveReverse_atom_augment
#print axioms originalSingleCurveReverse_atom_firstLetter
#print axioms originalSingleCurveReverse_atom_oppositeCorner_unit
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
