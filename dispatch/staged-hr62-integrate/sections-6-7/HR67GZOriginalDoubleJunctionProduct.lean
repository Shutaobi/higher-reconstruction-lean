import HigherReconstruction.HR67GZOriginalJunctionConvolution
import HigherReconstruction.HR67GZOriginalNativeLengthProduct
import HigherReconstruction.HR67GZOriginalLengthAppend

/-! The successive actual first-letter multiplications read the same
native word as the length-two prefix times the actual suffix. Both
doubled-letter labels and the order remain literal. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open scoped Classical
universe u
variable {I J : Type u} (q : GradedQuiver I J)

def originalLengthOneWord (a : J) : OriginalLengthWord q 1 :=
  ⟨⟨q.src a, [a], ⟨rfl, trivial⟩⟩, rfl⟩

def originalLengthTwoPrefix (a b : J) (h : q.dst a = q.src b) : OriginalLengthWord q 2 :=
  originalJunctionEquiv q 1 ⟨(a, originalLengthOneWord q b), h⟩

def originalDoubleJunction (n : ℕ) (a : J) (z : OriginalWordJunction q n)
    (h : q.dst a = q.src z.val.1) : OriginalWordJunction q (n+1) :=
  ⟨(a, originalJunctionEquiv q n z),
    h.trans (originalPrependAtJunction_start q n z).symm⟩

theorem originalDoubleJunction_reads (n : ℕ) (a : J) (z : OriginalWordJunction q n)
    (h : q.dst a = q.src z.val.1) :
    let p := (originalJunctionEquiv q (n+1) (originalDoubleJunction q n a z h)).val
    p.start = q.src a ∧ p.arrows = a :: z.val.1 :: z.val.2.val.arrows ∧
      finish q p.start p.arrows = originalWordFinish q n z.val.2 := by
  refine ⟨rfl, rfl, ?_⟩
  exact (originalPrependAtJunction_finish q (n+1) (originalDoubleJunction q n a z h)).trans
    (originalPrependAtJunction_finish q n z)

/-- The first two letters form an actual prefix and its terminal vertex
is the start of the original suffix. -/
theorem originalLengthTwoPrefix_suffix_match (n : ℕ) (a : J) (z : OriginalWordJunction q n)
    (h : q.dst a = q.src z.val.1) :
    originalWordFinish q 2 (originalLengthTwoPrefix q a z.val.1 h) =
      originalWordStart q n z.val.2 := z.property

theorem originalDoubleJunction_prefix_append (n : ℕ) (a : J) (z : OriginalWordJunction q n)
    (h : q.dst a = q.src z.val.1) :
    (originalJunctionEquiv q (n+1) (originalDoubleJunction q n a z h)).val =
      (originalLengthWordAppend q (originalLengthTwoPrefix q a z.val.1 h) z.val.2
        (originalLengthTwoPrefix_suffix_match q n a z h)).val := rfl

variable {k : Type u} [Field k]

theorem originalLengthTwoPrefix_product (a b : J) (h : q.dst a = q.src b) :
    Literal.prod (Literal.atom (k:=k) (q:=q) (q.src a) [a]) (Literal.atom (q.src b) [b]) =
      Literal.atom (q:=q) (originalLengthTwoPrefix q a b h).val.start
        (originalLengthTwoPrefix q a b h).val.arrows :=
  originalJunction_atom_product q 1 ⟨(a, originalLengthOneWord q b), h⟩

/-- Compose the two actual product legs and read the same native length
coefficient. The left grouping multiplies a and b first, the proof uses
the supplied inner and outer junction products, not an arrow swap. -/
theorem originalDoubleJunction_product_coeff (n : ℕ) (a : J)
    (z : OriginalWordJunction q n) (h : q.dst a = q.src z.val.1) :
    Literal.prod
        (Literal.prod (Literal.atom (k:=k) (q:=q) (q.src a) [a])
          (Literal.atom (q:=q) (q.src z.val.1) [z.val.1]))
        (Literal.atom (q:=q) z.val.2.val.start z.val.2.val.arrows) =
      originalLengthZeroExtend q ((n+1)+1) (originalJunctionCoeffEquiv q (n+1)
        (Pi.single (originalDoubleJunction q n a z h) (1 : k))) := by
  rw [Literal.prod_assoc, originalJunction_atom_product q n z]
  exact originalJunction_convolution_native_coefficient q (n+1) (originalDoubleJunction q n a z h)

#print axioms originalDoubleJunction_reads
#print axioms originalDoubleJunction_prefix_append
#print axioms originalDoubleJunction_product_coeff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
