import HigherReconstruction.GZSandwichBoundaryWord

/-! Exact finite length product on the original composable path arrays.
This separates the length cutoff from cohomological degree: degree-zero
original letters may occur in words of any length. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords
open CompletedQuotient CompletedGinzburg
open CompletedPathProduct (sumCuts_congr sumCuts_zero)
open scoped Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J)

def originalLengthZeroExtend (n : ℕ)
    (x : {p : q.Path // p.arrows.length = n} → k) : q.Path → k :=
  fun p => if h : p.arrows.length = n then x ⟨p,h⟩ else 0

theorem originalLengthZeroExtend_read (n : ℕ)
    (x : {p : q.Path // p.arrows.length = n} → k) (p : {p : q.Path // p.arrows.length = n}) :
    originalLengthZeroExtend q n x p.val = x p := dif_pos p.property

private theorem originalLengthFull_zero_off (n : ℕ)
    (x : {p : q.Path // p.arrows.length = n} → k) (v : I) (w : List J) (h : w.length ≠ n) :
    full q (originalLengthZeroExtend q n x) v w = 0 := by
  unfold full
  split
  · exact dif_neg h
  · rfl

theorem originalNativeLengthProduct_zero_off_sum {n m : ℕ}
    (x : {p : q.Path // p.arrows.length = n} → k)
    (y : {p : q.Path // p.arrows.length = m} → k)
    (p : q.Path) (h : p.arrows.length ≠ n+m) :
    Literal.prod (originalLengthZeroExtend q n x) (originalLengthZeroExtend q m y) p = 0 := by
  unfold Literal.prod CompletedPathProduct.mul
  rw [sumCuts_congr (g:=fun _ _ => 0) p.arrows, sumCuts_zero]
  intro l r he
  by_cases hl : l.length = n
  · have hr : r.length ≠ m := by
      intro hm
      apply h
      have h' := congrArg List.length he
      rw [List.length_append, hl, hm] at h'
      exact h'.symm
    rw [originalLengthFull_zero_off q m y (finish q p.start l) r hr, mul_zero]
  · rw [originalLengthFull_zero_off q n x p.start l hl, zero_mul]

def originalNativeLengthProduct {n m : ℕ}
    (x : {p : q.Path // p.arrows.length = n} → k)
    (y : {p : q.Path // p.arrows.length = m} → k) :
    {p : q.Path // p.arrows.length = n+m} → k :=
  fun p => Literal.prod (originalLengthZeroExtend q n x) (originalLengthZeroExtend q m y) p.val

theorem originalLengthZeroExtend_product {n m : ℕ}
    (x : {p : q.Path // p.arrows.length = n} → k)
    (y : {p : q.Path // p.arrows.length = m} → k) :
    originalLengthZeroExtend q (n+m) (originalNativeLengthProduct q x y) =
      Literal.prod (originalLengthZeroExtend q n x) (originalLengthZeroExtend q m y) := by
  funext p
  change (if h : p.arrows.length = n+m then originalNativeLengthProduct q x y ⟨p,h⟩ else 0) = _
  by_cases hp : p.arrows.length = n+m
  · exact dif_pos hp
  · rw [dif_neg hp]
    exact (originalNativeLengthProduct_zero_off_sum q x y p hp).symm

/-- Equality of the two actual finite product legs in the original
native algebra. Nothing about a completed tensor model is used. -/
theorem originalNativeLength_double_legs {n m r : ℕ}
    (x : {p : q.Path // p.arrows.length = n} → k)
    (y : {p : q.Path // p.arrows.length = m} → k)
    (z : {p : q.Path // p.arrows.length = r} → k) :
    originalLengthZeroExtend q ((n+m)+r) (originalNativeLengthProduct q (originalNativeLengthProduct q x y) z) =
    originalLengthZeroExtend q (n+(m+r)) (originalNativeLengthProduct q x (originalNativeLengthProduct q y z)) := by
  simp only [originalLengthZeroExtend_product, Literal.prod_assoc]

theorem originalNativeLength_double_legs_coeff {n m r : ℕ}
    (x : {p : q.Path // p.arrows.length = n} → k)
    (y : {p : q.Path // p.arrows.length = m} → k)
    (z : {p : q.Path // p.arrows.length = r} → k)
    (p : {p : q.Path // p.arrows.length = (n+m)+r}) :
    originalNativeLengthProduct q (originalNativeLengthProduct q x y) z p =
    originalNativeLengthProduct q x (originalNativeLengthProduct q y z)
      ⟨p.val, p.property.trans (Nat.add_assoc n m r)⟩ := by
  let p' : {p : q.Path // p.arrows.length = n+(m+r)} :=
    ⟨p.val, p.property.trans (Nat.add_assoc n m r)⟩
  calc
    _ = originalLengthZeroExtend q ((n+m)+r)
          (originalNativeLengthProduct q (originalNativeLengthProduct q x y) z) p.val :=
      (originalLengthZeroExtend_read q ((n+m)+r) _ p).symm
    _ = originalLengthZeroExtend q (n+(m+r))
          (originalNativeLengthProduct q x (originalNativeLengthProduct q y z)) p'.val :=
      congrFun (originalNativeLength_double_legs q x y z) p.val
    _ = _ := originalLengthZeroExtend_read q (n+(m+r)) _ p'

#print axioms originalNativeLengthProduct_zero_off_sum
#print axioms originalLengthZeroExtend_product
#print axioms originalNativeLength_double_legs_coeff
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
