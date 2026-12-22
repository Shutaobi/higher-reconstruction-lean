import HigherReconstruction.HR67GZOriginalAugmentationLengthOneProduct
import Mathlib.LinearAlgebra.Basis.Basic

/-! One finite ingress from the chosen VdB generator blocks to the
same original path product. Degree-zero blocks are indexed by their
chosen bases. The opposite degree-minus-one block is read through its
actual perfect pairing with that degree-zero block. Nothing here
supplies a completed tensor chart, differential, or weak map. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open CompletedGinzburg CompletedQuotient Literal
open scoped Classical

universe u
variable {k I : Type u} [Field k]

abbrev VdBChosenArrowIndex (B : I → I → Type u) := Σ i : I, Σ j : I, B i j

def vdBChosenQuiver (B : I → I → Type u) : GradedQuiver I (VdBChosenArrowIndex B) where
  src a := a.1
  dst a := a.2.1
  deg _ := 0

theorem vdBChosenDoubledLabels (B : I → I → Type u) (a : VdBChosenArrowIndex B) :
    let g := PCDual.GZ.gamma (vdBChosenQuiver B)
    g.src (PCDual.GZ.original a) = a.1 ∧ g.dst (PCDual.GZ.original a) = a.2.1 ∧
    g.src (PCDual.GZ.reverse a) = a.2.1 ∧ g.dst (PCDual.GZ.reverse a) = a.1 ∧
    g.deg (PCDual.GZ.original a) = 0 ∧ g.deg (PCDual.GZ.reverse a) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem vdBChosenTimeLabel (B : I → I → Type u) (i : I) :
    let g := PCDual.GZ.gamma (vdBChosenQuiver B)
    g.src (PCDual.GZ.time i) = i ∧ g.dst (PCDual.GZ.time i) = i ∧
    g.deg (PCDual.GZ.time i) = 2 := by
  exact ⟨rfl, rfl, rfl⟩

section Insert
variable {J : Type u} (q : GradedQuiver I J)

private def oneLetterValue (x : J → k) (p : q.Path) : k :=
  match p.arrows with
  | [a] => x a
  | _ => 0

/-- Inclusion into the actual complete product, supported only on
length one. It does not change any path or vertex. -/
def vdBNativeOneLetterInsert : (J → k) →ₗ[k] (q.Path → k) where
  toFun x := oneLetterValue q x
  map_add' x y := by
    funext p
    change oneLetterValue q (x + y) p = oneLetterValue q x p + oneLetterValue q y p
    cases hp : p.arrows with
    | nil => simp [oneLetterValue, hp]
    | cons a l => cases l <;> simp [oneLetterValue, hp]
  map_smul' c x := by
    funext p
    change oneLetterValue q (c • x) p = c • oneLetterValue q x p
    cases hp : p.arrows with
    | nil => simp [oneLetterValue, hp]
    | cons a l => cases l <;> simp [oneLetterValue, hp]

theorem vdBNativeOneLetterInsert_projects (x : J → k) (a : J) :
    originalNativeLengthOneProjection q (vdBNativeOneLetterInsert q x) a = x a := rfl

end Insert

section Frame
variable {B W V : I → I → Type u}
  [∀ i j, AddCommGroup (W i j)] [∀ i j, Module k (W i j)]
  [∀ i j, AddCommGroup (V i j)] [∀ i j, Module k (V i j)]

/-- The second family is indexed by the same i,j as W, but is
the *opposite* degree-minus-one corner V_{j,i}. -/
abbrev VdBChosenGeneratorBlocks (k : Type u) (W V : I → I → Type u) :=
  (∀ i j, W i j) × ((∀ i j, V i j) × (I → k))

variable (b : ∀ i j, Module.Basis (B i j) k (W i j))
  (eta : ∀ i j, V i j ≃ₗ[k] (W i j →ₗ[k] k))

def vdBChosenFirstLetterArray :
    VdBChosenGeneratorBlocks k W V →ₗ[k] (Letter I (VdBChosenArrowIndex B) → k) where
  toFun x := fun
    | .inl (.inl a) => (b a.1 a.2.1).repr (x.1 a.1 a.2.1) a.2.2
    | .inl (.inr a) => eta a.1 a.2.1 (x.2.1 a.1 a.2.1) (b a.1 a.2.1 a.2.2)
    | .inr i => x.2.2 i
  map_add' x y := by
    funext l
    cases l with
    | inl l =>
      cases l with
      | inl a =>
        exact congrArg (fun t : B a.1 a.2.1 →₀ k => t a.2.2)
          (map_add (b a.1 a.2.1).repr (x.1 a.1 a.2.1) (y.1 a.1 a.2.1))
      | inr a =>
        exact congrArg (fun t : W a.1 a.2.1 →ₗ[k] k => t (b a.1 a.2.1 a.2.2))
          (map_add (eta a.1 a.2.1) (x.2.1 a.1 a.2.1) (y.2.1 a.1 a.2.1))
    | inr i => rfl
  map_smul' c x := by
    funext l
    cases l with
    | inl l =>
      cases l with
      | inl a =>
        exact congrArg (fun t : B a.1 a.2.1 →₀ k => t a.2.2)
          (map_smul (b a.1 a.2.1).repr c (x.1 a.1 a.2.1))
      | inr a =>
        exact congrArg (fun t : W a.1 a.2.1 →ₗ[k] k => t (b a.1 a.2.1 a.2.2))
          (map_smul (eta a.1 a.2.1) c (x.2.1 a.1 a.2.1))
    | inr i => rfl

def vdBChosenNativeGeneratorMap :
    VdBChosenGeneratorBlocks k W V →ₗ[k] ((PCDual.GZ.gamma (vdBChosenQuiver B)).Path → k) :=
  (vdBNativeOneLetterInsert (PCDual.GZ.gamma (vdBChosenQuiver B))).comp
    (vdBChosenFirstLetterArray b eta)

theorem vdBChosenNativeGeneratorMap_forward (x : VdBChosenGeneratorBlocks k W V)
    (i j : I) (a : B i j) :
    originalNativeLengthOneProjection (PCDual.GZ.gamma (vdBChosenQuiver B))
      (vdBChosenNativeGeneratorMap b eta x) (PCDual.GZ.original ⟨i, j, a⟩) =
      (b i j).repr (x.1 i j) a := rfl

theorem vdBChosenNativeGeneratorMap_reverse (x : VdBChosenGeneratorBlocks k W V)
    (i j : I) (a : B i j) :
    originalNativeLengthOneProjection (PCDual.GZ.gamma (vdBChosenQuiver B))
      (vdBChosenNativeGeneratorMap b eta x) (PCDual.GZ.reverse ⟨i, j, a⟩) =
      eta i j (x.2.1 i j) (b i j a) := rfl

theorem vdBChosenNativeGeneratorMap_time (x : VdBChosenGeneratorBlocks k W V) (i : I) :
    originalNativeLengthOneProjection (PCDual.GZ.gamma (vdBChosenQuiver B))
      (vdBChosenNativeGeneratorMap b eta x) (PCDual.GZ.time i) = x.2.2 i := rfl

end Frame

#print axioms vdBChosenDoubledLabels
#print axioms vdBChosenTimeLabel
#print axioms vdBNativeOneLetterInsert_projects
#print axioms vdBChosenNativeGeneratorMap_forward
#print axioms vdBChosenNativeGeneratorMap_reverse
#print axioms vdBChosenNativeGeneratorMap_time
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
