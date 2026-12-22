import HigherReconstruction.DiagonalSelectedCellConvolution
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
open scoped Classical
universe u v w
variable {k : Type u} {h : Type v} [Field k] [Field h] {A : Type w} {N : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 100000

abbrev Mat (k : Type u) [Field k] (A : Type w) (N : ℕ) := Fin N → Fin N → Letters k A

def matrixChange (f : k →+* h) : Mat k A N →+ Mat h A N where
  toFun := matChange f
  map_zero' := by funext i j; exact map_zero (rowChange f A)
  map_add' x y := by funext i j; exact map_add (rowChange f A) _ _

@[simp] theorem matrixChange_apply (f : k →+* h) (x : Mat k A N) :
    matrixChange f x = matChange f x := rfl

theorem matrix_inj (f : k →+* h) : Function.Injective (matrixChange (A:=A) (N:=N) f) := by
  intro x y e
  funext i j
  apply row_inj f
  exact congrFun (congrFun e i) j

def curved (m : Ops k A) (δ : Mat k A N) : Mat k A N := fun i j =>
  ∑ n ∈ Finset.range N, contract m (List.replicate n δ) i j []

def diff (m : Ops k A) (δ ε : Mat k A N) (x : Mat k A N) : Mat k A N := fun i j =>
  ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N,
    contract m (List.replicate r δ ++ [x] ++ List.replicate s ε) i j []

def comp (m : Ops k A) (δ ε η : Mat k A N) (x y : Mat k A N) : Mat k A N := fun i j =>
  ∑ r ∈ Finset.range N, ∑ s ∈ Finset.range N, ∑ t ∈ Finset.range N,
    contract m (List.replicate r δ ++ [x] ++ List.replicate s ε ++ [y] ++ List.replicate t η) i j []

theorem curved_change (f : k →+* h) (m : Ops k A) (δ : Mat k A N) :
    matrixChange f (curved m δ) = curved (ops f m) (matrixChange f δ) := by
  funext i j
  change rowChange f A (curved m δ i j) = _
  simp only [curved,map_sum,contract_map,List.map_replicate,matrixChange_apply]

theorem diff_change (f : k →+* h) (m : Ops k A) (δ ε x : Mat k A N) :
    matrixChange f (diff m δ ε x) = diff (ops f m) (matrixChange f δ) (matrixChange f ε) (matrixChange f x) := by
  funext i j
  change rowChange f A (diff m δ ε x i j) = _
  simp only [diff,map_sum,contract_map,List.map_append,List.map_cons,List.map_nil,List.map_replicate,matrixChange_apply]

theorem comp_change (f : k →+* h) (m : Ops k A) (δ ε η x y : Mat k A N) :
    matrixChange f (comp m δ ε η x y) =
      comp (ops f m) (matrixChange f δ) (matrixChange f ε) (matrixChange f η)
        (matrixChange f x) (matrixChange f y) := by
  funext i j
  change rowChange f A (comp m δ ε η x y i j) = _
  simp only [comp,map_sum,contract_map,List.map_append,List.map_cons,List.map_nil,List.map_replicate,matrixChange_apply]

/-- The matrix arrow degree is the suspended label-degree with the
chosen shift difference for its source and target cells. -/
def IsGrade (g : A → ℤ) (s t : Fin N → ℤ) (d : ℤ) (x : Mat k A N) : Prop :=
  ∀ i j a, a ∈ (x i j).support → g a = d + s i - t j

theorem grade_iff (f : k →+* h) (g : A → ℤ) (s t : Fin N → ℤ) (d : ℤ) (x : Mat k A N) :
    IsGrade g s t d (matrixChange f x) ↔ IsGrade g s t d x := by
  unfold IsGrade
  simp only [matrixChange_apply,matChange,row_support]

theorem strict_iff (f : k →+* h) (δ : Mat k A N) :
    (∀ i j, j ≤ i → matrixChange f δ i j = 0) ↔ ∀ i j, j ≤ i → δ i j = 0 := by
  constructor
  · intro H i j e
    exact row_inj f ((H i j e).trans (map_zero (rowChange f A)).symm)
  · intro H i j e
    change rowChange f A (δ i j) = 0
    rw [H i j e,map_zero]

#print axioms matrix_inj
#print axioms curved_change
#print axioms diff_change
#print axioms comp_change
#print axioms grade_iff
#print axioms strict_iff
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
