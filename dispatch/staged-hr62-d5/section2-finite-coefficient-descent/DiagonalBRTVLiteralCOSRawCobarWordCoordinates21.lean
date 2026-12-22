import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarParity21

/-! The original raw block algebra has actual finitely supported word
coordinates. This is the pinned free algebra's own monoid algebra
equivalence, with exact generator and ordered word reads. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

def rawCobWordCoordinates21 (k : Type) [Field k] (J : ℤ → Type) :
    RawBlockAlgebra21 k J ≃ₐ[k] Words k (NonemptyBlock21 J) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

theorem rawCobWordCoordinates_block21 (b : NonemptyBlock21 J) :
    rawCobWordCoordinates21 k J (bareBlock21 k b) = word [b] := by
  let F : NonemptyBlock21 J → Words k (NonemptyBlock21 J) :=
    fun c => MonoidAlgebra.of k (FreeMonoid (NonemptyBlock21 J)) (FreeMonoid.of c)
  change FreeAlgebra.lift k F (FreeAlgebra.ι k b) = word [b]
  exact (FreeAlgebra.lift_ι_apply (R:=k) F b).trans rfl

theorem rawCobWordCoordinates_word21 (bs : List (NonemptyBlock21 J)) :
    rawCobWordCoordinates21 k J (rawCobBlockWord21 k bs) = word bs := by
  induction bs with
  | nil =>
    change rawCobWordCoordinates21 k J 1 = word []
    rw [map_one,word_nil]
  | cons b bs ih =>
    change rawCobWordCoordinates21 k J (bareBlock21 k b * rawCobBlockWord21 k bs) =
      word (b::bs)
    have h : word (k:=k) (b::bs) = word [b] * word bs := word_append [b] bs
    rw [map_mul,rawCobWordCoordinates_block21,ih,← h]

#print axioms rawCobWordCoordinates21
#print axioms rawCobWordCoordinates_block21
#print axioms rawCobWordCoordinates_word21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
