import HROriginalKMClosedVParallelNodeSections
import HROriginalKMClosedReducedTreeIncidence
import HROriginalKMClosedNilLaurentPolynomialCech

/-! Constant changes on the five normalization components remove
the four global node discrepancies, once the translated node is
recognized as the same point on V₂ and V₃. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open Polynomial (C)
universe u
variable (K : Type u) [Field K]

structure ClosedNativeNormalizationZero where
  L : Fin 4 → Polynomial K
  R : Fin 4 → Polynomial K
  fifthLeft : Polynomial K
  fifthTwo : Polynomial K
  fifthThree : Polynomial K
  fifthTorus : Fin 5 → ClosedVReferenceTorus K

def closedNativeNormalizationShift (s : ClosedNativeNormalizationZero K) (z : Fin 5 → K) :
    ClosedNativeNormalizationZero K where
  L := fun j => s.L j + C (z j.castSucc)
  R := fun j => s.R j + C (z j.castSucc)
  fifthLeft := s.fifthLeft + C (z 4)
  fifthTwo := s.fifthTwo + C (z 4)
  fifthThree := s.fifthThree + C (z 4)
  fifthTorus := fun r => s.fifthTorus r + closedVReferenceRead K (C (z 4))

def closedNativeNormalizationNodeDefect (s : ClosedNativeNormalizationZero K) (j : Fin 4) : K :=
  match j.val with
  | 0 => closedVPointValue K 0 (s.R 0) - closedVPointValue K 0 (s.L 1)
  | 1 => closedVPointValue K 0 (s.R 1) - closedVPointValue K 0 (s.L 2)
  | 2 => closedVPointValue K 0 (s.R 2) - closedVPointValue K 0 (s.L 3)
  | _ => closedVPointValue K 1 (s.L 2) - closedVPointValue K 0 s.fifthTwo

def closedNativeNormalizationVThreeDefect (s : ClosedNativeNormalizationZero K) : K :=
  closedVPointValue K 1 (s.R 2) - closedVPointValue K 0 s.fifthThree

theorem closedNativeNormalizationShift_node (s : ClosedNativeNormalizationZero K) (z : Fin 5 → K) (j : Fin 4) :
    closedNativeNormalizationNodeDefect K (closedNativeNormalizationShift K s z) j =
      closedNativeNormalizationNodeDefect K s j - closedVReducedTreeDiff z j := by
  fin_cases j
  · change closedVPointValue K 0 (s.R 0+C (z 0))-closedVPointValue K 0 (s.L 1+C (z 1)) =
      (closedVPointValue K 0 (s.R 0)-closedVPointValue K 0 (s.L 1))-(z 1-z 0)
    rw [map_add,map_add,closedVPointValue_C,closedVPointValue_C]
    abel
  · change closedVPointValue K 0 (s.R 1+C (z 1))-closedVPointValue K 0 (s.L 2+C (z 2)) =
      (closedVPointValue K 0 (s.R 1)-closedVPointValue K 0 (s.L 2))-(z 2-z 1)
    rw [map_add,map_add,closedVPointValue_C,closedVPointValue_C]
    abel
  · change closedVPointValue K 0 (s.R 2+C (z 2))-closedVPointValue K 0 (s.L 3+C (z 3)) =
      (closedVPointValue K 0 (s.R 2)-closedVPointValue K 0 (s.L 3))-(z 3-z 2)
    rw [map_add,map_add,closedVPointValue_C,closedVPointValue_C]
    abel
  · change closedVPointValue K 1 (s.L 2+C (z 2))-closedVPointValue K 0 (s.fifthTwo+C (z 4)) =
      (closedVPointValue K 1 (s.L 2)-closedVPointValue K 0 s.fifthTwo)-(z 4-z 2)
    rw [map_add,map_add,closedVPointValue_C,closedVPointValue_C]
    abel

theorem closedNativeNormalizationShift_VThree (s : ClosedNativeNormalizationZero K) (z : Fin 5 → K) :
    closedNativeNormalizationVThreeDefect K (closedNativeNormalizationShift K s z) =
      closedNativeNormalizationVThreeDefect K s - closedVReducedTreeDiff z 3 := by
  change closedVPointValue K 1 (s.R 2+C (z 2))-closedVPointValue K 0 (s.fifthThree+C (z 4)) =
    (closedVPointValue K 1 (s.R 2)-closedVPointValue K 0 s.fifthThree)-(z 4-z 2)
  rw [map_add,map_add,closedVPointValue_C,closedVPointValue_C]
  abel

theorem closedNativeNormalizationNodes_adjust (s : ClosedNativeNormalizationZero K)
    (h : closedNativeNormalizationVThreeDefect K s = closedNativeNormalizationNodeDefect K s 3) :
    ∃ z : Fin 5 → K,
      (∀ j, closedNativeNormalizationNodeDefect K (closedNativeNormalizationShift K s z) j = 0) ∧
      closedNativeNormalizationVThreeDefect K (closedNativeNormalizationShift K s z) = 0 := by
  obtain ⟨z,hz⟩ := closedVReducedTreeDiff_surjective (closedNativeNormalizationNodeDefect K s)
  refine ⟨z,?_,?_⟩
  · intro j
    rw [closedNativeNormalizationShift_node, congrFun hz j, sub_self]
  · rw [closedNativeNormalizationShift_VThree, congrFun hz 3, h, sub_self]

#print axioms closedNativeNormalizationShift_node
#print axioms closedNativeNormalizationNodes_adjust
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
