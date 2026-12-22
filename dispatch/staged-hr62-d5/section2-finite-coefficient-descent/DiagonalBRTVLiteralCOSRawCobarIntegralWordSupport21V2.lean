import HigherReconstruction.DiagonalBRTVLiteralCOSRawCobarWordCoordinates21

/-! Literal integer weight submodules and exhaustive total-letter
length support in the original raw algebra. Length here counts the
underlying original letters, not just the number of blocks. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k : Type} [Field k] {J : ℤ → Type}

def rawCobGeneratorWeight21 (b : NonemptyBlock21 J) : ℤ :=
  degree (susp J) b.val + 1

def rawCobLetterLength21 (bs : List (NonemptyBlock21 J)) : ℕ :=
  (bs.map fun b => b.val.length).sum

theorem rawCobLetterLength_append21 (as bs : List (NonemptyBlock21 J)) :
    rawCobLetterLength21 (as++bs) = rawCobLetterLength21 as + rawCobLetterLength21 bs := by
  simp [rawCobLetterLength21,List.sum_append]

def rawCobIntegralPiece21 (k : Type) [Field k] (J : ℤ → Type) (n : ℤ) :
    Submodule k (RawBlockAlgebra21 k J) :=
  (BarTriangular.Homogeneous k rawCobGeneratorWeight21 n).comap (rawCobWordCoordinates21 k J).toLinearMap

def rawCobLengthSupport21 (k : Type) [Field k] (J : ℤ → Type) (n : ℕ) :
    Submodule k (RawBlockAlgebra21 k J) :=
  (BarTriangular.Supported k (fun bs : List (NonemptyBlock21 J) => rawCobLetterLength21 bs ≤ n)).comap
    (rawCobWordCoordinates21 k J).toLinearMap

theorem mem_rawCobIntegralPiece21 (n : ℤ) (x : RawBlockAlgebra21 k J) :
    x ∈ rawCobIntegralPiece21 k J n ↔
      ∀ q ∈ (rawCobWordCoordinates21 k J x).support,
        rawCobBlockWeight21 (FreeMonoid.toList q) = n :=
  Finsupp.mem_supported k _

theorem mem_rawCobLengthSupport21 (n : ℕ) (x : RawBlockAlgebra21 k J) :
    x ∈ rawCobLengthSupport21 k J n ↔
      ∀ q ∈ (rawCobWordCoordinates21 k J x).support,
        rawCobLetterLength21 (FreeMonoid.toList q) ≤ n :=
  Finsupp.mem_supported k _

theorem rawCobIntegralPiece_word21 (bs : List (NonemptyBlock21 J)) :
    rawCobBlockWord21 k bs ∈ rawCobIntegralPiece21 k J (rawCobBlockWeight21 bs) := by
  change rawCobWordCoordinates21 k J (rawCobBlockWord21 k bs) ∈
    BarTriangular.Homogeneous k rawCobGeneratorWeight21 (rawCobBlockWeight21 bs)
  rw [rawCobWordCoordinates_word21]
  exact word_grade rawCobGeneratorWeight21 bs

theorem rawCobIntegralPiece_mul21 {i j : ℤ} {x y : RawBlockAlgebra21 k J}
    (hx : x ∈ rawCobIntegralPiece21 k J i) (hy : y ∈ rawCobIntegralPiece21 k J j) :
    x*y ∈ rawCobIntegralPiece21 k J (i+j) := by
  change rawCobWordCoordinates21 k J x ∈ BarTriangular.Homogeneous k rawCobGeneratorWeight21 i at hx
  change rawCobWordCoordinates21 k J y ∈ BarTriangular.Homogeneous k rawCobGeneratorWeight21 j at hy
  change rawCobWordCoordinates21 k J (x*y) ∈ BarTriangular.Homogeneous k rawCobGeneratorWeight21 (i+j)
  rw [map_mul]
  exact grade_mul hx hy

theorem rawCobLengthSupport_word21 (bs : List (NonemptyBlock21 J)) :
    rawCobBlockWord21 k bs ∈ rawCobLengthSupport21 k J (rawCobLetterLength21 bs) := by
  change rawCobWordCoordinates21 k J (rawCobBlockWord21 k bs) ∈
    BarTriangular.Supported k (fun a => rawCobLetterLength21 a ≤ rawCobLetterLength21 bs)
  rw [rawCobWordCoordinates_word21]
  exact supported_word (le_refl _)

theorem rawCobLengthSupport_mul21 {i j : ℕ} {x y : RawBlockAlgebra21 k J}
    (hx : x ∈ rawCobLengthSupport21 k J i) (hy : y ∈ rawCobLengthSupport21 k J j) :
    x*y ∈ rawCobLengthSupport21 k J (i+j) := by
  change rawCobWordCoordinates21 k J x ∈
    BarTriangular.Supported k (fun a => rawCobLetterLength21 a ≤ i) at hx
  change rawCobWordCoordinates21 k J y ∈
    BarTriangular.Supported k (fun a => rawCobLetterLength21 a ≤ j) at hy
  change rawCobWordCoordinates21 k J (x*y) ∈
    BarTriangular.Supported k (fun a => rawCobLetterLength21 a ≤ i+j)
  rw [map_mul]
  refine supported_mul hx hy ?_
  intro a b ha hb
  rw [rawCobLetterLength_append21]
  exact Nat.add_le_add ha hb

theorem rawCobLengthSupport_exhaustive21 (x : RawBlockAlgebra21 k J) :
    ∃ n, x ∈ rawCobLengthSupport21 k J n := by
  classical
  let f : FreeMonoid (NonemptyBlock21 J) → ℕ :=
    fun q => rawCobLetterLength21 (FreeMonoid.toList q)
  refine ⟨(rawCobWordCoordinates21 k J x).support.sup f, (mem_rawCobLengthSupport21 _ x).mpr ?_⟩
  intro q hq
  exact Finset.le_sup (f:=f) hq

#print axioms mem_rawCobIntegralPiece21
#print axioms mem_rawCobLengthSupport21
#print axioms rawCobIntegralPiece_word21
#print axioms rawCobIntegralPiece_mul21
#print axioms rawCobLengthSupport_word21
#print axioms rawCobLengthSupport_mul21
#print axioms rawCobLengthSupport_exhaustive21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
