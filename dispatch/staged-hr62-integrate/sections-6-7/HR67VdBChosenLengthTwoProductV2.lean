import HigherReconstruction.HR67VdBChosenLengthOneFrame

/-! The concrete first product of the chosen generator frame.
For a composable two-letter word the only contribution from two
first-layer inputs is their middle cut. In particular degree-zero
and eta-dual inputs compose with their actual opposite labels. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical

universe u
variable {k I : Type u} [Field k]

section Cut
variable {J : Type u} (q : GradedQuiver I J)

private theorem vdBOneLetterFull_empty (x : J → k) (i : I) :
    full q (vdBNativeOneLetterInsert q x) i [] = 0 := by
  unfold full
  split <;> rfl

private theorem vdBOneLetterFull_single (x : J → k) (a : J) :
    full q (vdBNativeOneLetterInsert q x) (q.src a) [a] = x a := by
  have h : q.Composable (q.src a) [a] := ⟨rfl, trivial⟩
  simpa only [full, dif_pos h] using vdBNativeOneLetterInsert_projects q x a

/-- Not the atom-only formula: x and y are arbitrary coefficient
vectors of the actual chosen length-one insertions. -/
theorem vdBNativeOneLetterInsert_product_lengthTwo
    (x y : J → k) (a b : J) (h : q.dst a = q.src b) :
    Literal.prod (vdBNativeOneLetterInsert q x) (vdBNativeOneLetterInsert q y)
      (originalLengthTwoPrefix q a b h).val = x a * y b := by
  let X := vdBNativeOneLetterInsert q x
  let Y := vdBNativeOneLetterInsert q y
  change full q X (q.src a) [] * full q Y (q.src a) [a,b] +
      (full q X (q.src a) [a] * full q Y (q.dst a) [b] +
       full q X (q.src a) [a,b] * full q Y (q.dst b) []) = _
  have hx0 : full q X (q.src a) [] = 0 := vdBOneLetterFull_empty q x (q.src a)
  have hy0 : full q Y (q.dst b) [] = 0 := vdBOneLetterFull_empty q y (q.dst b)
  have hx1 : full q X (q.src a) [a] = x a := vdBOneLetterFull_single q x a
  have hy1 : full q Y (q.dst a) [b] = y b :=
    (congrArg (fun i => full q Y i [b]) h).trans (vdBOneLetterFull_single q y b)
  rw [hx0, hy0, hx1, hy1, zero_mul, mul_zero, add_zero, zero_add]

end Cut

section Chosen
variable {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]
  (basis : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

/-- The literal i→m→j ordered corner: the right letter is opposite
to the chosen j→m degree-zero basis label. -/
theorem vdBChosenNativeProduct_forward_reverse
    (x y : VdBChosenGeneratorBlocks k W V) (i m j : I) (a : B i m) (b : B j m) :
    Literal.prod (vdBChosenNativeGeneratorMap basis eta x)
        (vdBChosenNativeGeneratorMap basis eta y)
      (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
        (PCDual.GZ.original ⟨i,m,a⟩) (PCDual.GZ.reverse ⟨j,m,b⟩) rfl).val =
      (basis i m).repr (x.1 i m) a * eta j m (y.2.1 j m) (basis j m b) := by
  let g := PCDual.GZ.gamma (vdBChosenQuiver B)
  exact vdBNativeOneLetterInsert_product_lengthTwo g
    (vdBChosenFirstLetterArray basis eta x) (vdBChosenFirstLetterArray basis eta y)
    (PCDual.GZ.original ⟨i,m,a⟩) (PCDual.GZ.reverse ⟨j,m,b⟩) rfl

/-- The other order is the actual i→m→j corner with reverse of
m→i first. This is not an interchange inside a word. -/
theorem vdBChosenNativeProduct_reverse_forward
    (x y : VdBChosenGeneratorBlocks k W V) (i m j : I) (a : B m i) (b : B m j) :
    Literal.prod (vdBChosenNativeGeneratorMap basis eta x)
        (vdBChosenNativeGeneratorMap basis eta y)
      (originalLengthTwoPrefix (PCDual.GZ.gamma (vdBChosenQuiver B))
        (PCDual.GZ.reverse ⟨m,i,a⟩) (PCDual.GZ.original ⟨m,j,b⟩) rfl).val =
      eta m i (x.2.1 m i) (basis m i a) * (basis m j).repr (y.1 m j) b := by
  let g := PCDual.GZ.gamma (vdBChosenQuiver B)
  exact vdBNativeOneLetterInsert_product_lengthTwo g
    (vdBChosenFirstLetterArray basis eta x) (vdBChosenFirstLetterArray basis eta y)
    (PCDual.GZ.reverse ⟨m,i,a⟩) (PCDual.GZ.original ⟨m,j,b⟩) rfl

end Chosen

#print axioms vdBNativeOneLetterInsert_product_lengthTwo
#print axioms vdBChosenNativeProduct_forward_reverse
#print axioms vdBChosenNativeProduct_reverse_forward
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
