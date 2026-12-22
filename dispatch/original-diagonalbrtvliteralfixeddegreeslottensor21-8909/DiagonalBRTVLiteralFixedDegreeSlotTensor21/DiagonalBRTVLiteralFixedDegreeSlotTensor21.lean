import HigherReconstruction.DiagonalBRTVParity
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! One actual integer-degree literal matrix slot. Its free coordinates are
the original allowed index pairs. Scalar extension is over the matrix
coefficient ring, not tensoring the completed coefficient ring over the
ground field. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open scoped TensorProduct
universe u v

private abbrev literalEntryAllowed21 (s t : Shape) (n : ℤ) (ij : t.idx × s.idx) : Prop :=
  2 * ((n + t.w ij.1 - s.w ij.2) / 2) = n + t.w ij.1 - s.w ij.2

abbrev LiteralAllowedEntry21 (s t : Shape) (n : ℤ) :=
  {ij : t.idx × s.idx // literalEntryAllowed21 s t n ij}

def literalSlotCoordinateEquiv21 (s t : Shape) (A : Type u) [CommRing A] (n : ℤ) :
    (s.entries t A n) ≃ₗ[A] (LiteralAllowedEntry21 s t n → A) where
  toFun x p := x.val p.val.1 p.val.2
  invFun x :=
    ⟨Matrix.of (fun i j => if h : literalEntryAllowed21 s t n (i,j) then x ⟨(i,j),h⟩ else 0),
      by
        intro i j h
        exact dif_neg h⟩
  left_inv x := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    by_cases h : literalEntryAllowed21 s t n (i,j)
    · exact dif_pos h
    · exact (dif_neg h).trans (x.property i j h).symm
  right_inv x := by
    funext p
    exact dif_pos p.property
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def literalSlotBasis21 (s t : Shape) (A : Type u) [CommRing A] (n : ℤ) :
    Module.Basis (LiteralAllowedEntry21 s t n) A (s.entries t A n) := by
  letI : Fintype (LiteralAllowedEntry21 s t n) := Fintype.ofFinite _
  exact (Pi.basisFun A (LiteralAllowedEntry21 s t n)).map
    (literalSlotCoordinateEquiv21 s t A n).symm

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

def literalSlotTensorEquiv21 (s t : Shape) (n : ℤ) :
    B ⊗[A] (s.entries t A n) ≃ₗ[B] (s.entries t B n) :=
  ((literalSlotBasis21 s t A n).baseChange B).repr.trans (literalSlotBasis21 s t B n).repr.symm

theorem literalSlotTensorEquiv_basis21 (s t : Shape) (n : ℤ)
    (i : LiteralAllowedEntry21 s t n) :
    literalSlotTensorEquiv21 (A:=A) (B:=B) s t n ((1 : B) ⊗ₜ[A] (literalSlotBasis21 s t A n) i) =
      (literalSlotBasis21 s t B n) i := by
  let b := (literalSlotBasis21 s t A n).baseChange B
  rw [← show b i = (1 : B) ⊗ₜ[A] (literalSlotBasis21 s t A n) i from
    Module.Basis.baseChange_apply _ _ _]
  change (literalSlotBasis21 s t B n).repr.symm (b.repr (b i)) =
    (literalSlotBasis21 s t B n) i
  rw [Module.Basis.repr_self,Module.Basis.repr_symm_single]
  simp

#print axioms literalSlotCoordinateEquiv21
#print axioms literalSlotTensorEquiv21
#print axioms literalSlotTensorEquiv_basis21
end HigherReconstruction.PointRecovery.Morita.Z2
end
