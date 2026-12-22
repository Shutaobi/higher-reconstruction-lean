import D5ActualAffineCBHRepDeltaSlots
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The six blocks are exactly the fibres of the original δ row
labels, not an independent tuple of arbitrarily reindexed matrices. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Extending.AffinePresentation.UniversalDelta
open DeltaMatrices (Mat)

def DeltaVertexRows (v : Option V) := {j : Fin 8 // rowVertex j = v}

instance (v : Option V) : Fintype (DeltaVertexRows v) :=
  inferInstanceAs (Fintype {j : Fin 8 // rowVertex j = v})
instance (v : Option V) : DecidableEq (DeltaVertexRows v) :=
  inferInstanceAs (DecidableEq {j : Fin 8 // rowVertex j = v})

def deltaVertexDim : Option V → ℕ
  | none => 1
  | some j => ![1, 2, 2, 1, 1] j

theorem deltaVertexRows_card (v : Option V) :
    Fintype.card (DeltaVertexRows v) = deltaVertexDim v := by
  rcases v with _ | j
  · decide
  · fin_cases j <;> decide

def deltaRowsSigma : (Σ v, DeltaVertexRows v) ≃ Fin 8 where
  toFun p := p.2.val
  invFun j := ⟨rowVertex j, ⟨j, rfl⟩⟩
  left_inv p := by
    rcases p with ⟨v, j, hj⟩
    cases hj
    rfl
  right_inv _ := rfl

universe u
variable (S : Type u) [CommRing S]

abbrev DeltaVertexMatrices := (v : Option V) → Matrix (DeltaVertexRows v) (DeltaVertexRows v) S

def deltaAssembleBlocks : DeltaVertexMatrices S →+* Mat S :=
  (Matrix.reindexAlgEquiv S S deltaRowsSigma).toRingEquiv.toRingHom.comp
    (Matrix.blockDiagonal'RingHom DeltaVertexRows S)

theorem deltaAssembleBlocks_same (m : DeltaVertexMatrices S) (v : Option V) (i j : DeltaVertexRows v) :
    deltaAssembleBlocks S m i.val j.val = m v i j := by
  have hi : deltaRowsSigma.symm i.val = ⟨v, i⟩ :=
    deltaRowsSigma.injective (deltaRowsSigma.apply_symm_apply i.val)
  have hj : deltaRowsSigma.symm j.val = ⟨v, j⟩ :=
    deltaRowsSigma.injective (deltaRowsSigma.apply_symm_apply j.val)
  change Matrix.blockDiagonal' m (deltaRowsSigma.symm i.val) (deltaRowsSigma.symm j.val) = _
  rw [hi, hj, Matrix.blockDiagonal'_apply_eq]

theorem deltaAssembleBlocks_different (m : DeltaVertexMatrices S) (i j : Fin 8)
    (h : rowVertex i ≠ rowVertex j) :
    deltaAssembleBlocks S m i j = 0 :=
  Matrix.blockDiagonal'_apply_ne m ⟨i, rfl⟩ ⟨j, rfl⟩ h

#print axioms deltaVertexRows_card
#print axioms deltaAssembleBlocks_same
#print axioms deltaAssembleBlocks_different
end UniversalDelta
