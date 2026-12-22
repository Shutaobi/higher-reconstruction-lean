import D5ActualAffineCBHRepDeltaVertexBlockAssemble

/-! Reading and assembling the original δ blocks are inverse on the
literal fibre-labelled block-diagonal matrices, including products. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

universe u
variable (S : Type u) [CommRing S]

def deltaRestrictBlocks (M : Mat S) : DeltaVertexMatrices S :=
  fun _ => Matrix.of fun i j => M i.val j.val

theorem deltaRestrictAssemble (m : DeltaVertexMatrices S) :
    deltaRestrictBlocks S (deltaAssembleBlocks S m) = m := by
  funext v
  apply Matrix.ext
  intro i j
  exact deltaAssembleBlocks_same S m v i j

theorem deltaAssembleRestrict (M : Mat S) (h : ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → M i j = 0) :
    deltaAssembleBlocks S (deltaRestrictBlocks S M) = M := by
  apply Matrix.ext
  intro i j
  by_cases hij : rowVertex i = rowVertex j
  · exact deltaAssembleBlocks_same S (deltaRestrictBlocks S M) (rowVertex i) ⟨i, rfl⟩ ⟨j, hij.symm⟩
  · exact (deltaAssembleBlocks_different S (deltaRestrictBlocks S M) i j hij).trans (h i j hij).symm

theorem deltaRestrict_one : deltaRestrictBlocks S (1 : Mat S) = 1 :=
  (congrArg (deltaRestrictBlocks S) (deltaAssembleBlocks S).map_one).symm.trans (deltaRestrictAssemble S 1)

theorem deltaRestrict_mul (M N : Mat S)
    (hM : ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → M i j = 0)
    (hN : ∀ i j : Fin 8, rowVertex i ≠ rowVertex j → N i j = 0) :
    deltaRestrictBlocks S (M * N) = deltaRestrictBlocks S M * deltaRestrictBlocks S N := by
  have h : deltaAssembleBlocks S (deltaRestrictBlocks S M * deltaRestrictBlocks S N) = M * N := by
    rw [map_mul, deltaAssembleRestrict S M hM, deltaAssembleRestrict S N hN]
  exact (congrArg (deltaRestrictBlocks S) h).symm.trans (deltaRestrictAssemble S _)

#print axioms deltaRestrictAssemble
#print axioms deltaAssembleRestrict
#print axioms deltaRestrict_one
#print axioms deltaRestrict_mul
end UniversalDelta
