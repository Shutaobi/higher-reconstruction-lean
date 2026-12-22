import HigherReconstruction.KVSplit
/-! Linearity at the selected slots of the unchanged finite, signed
matrix operations. The twist blocks already use actual shifted slots. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

def entry (r s : Fin N) : Mat k A N →ₗ[k] Letters k A where
  toFun x := x r s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Witness a literal partial linear map (not a hypothesis about the
Tw comparison). -/
def Lin {V : Type*} [AddCommGroup V] [Module k V] (f : Mat k A N → V) : Prop :=
  ∃ L : Mat k A N →ₗ[k] V, ∀ x, L x = f x

theorem lin_sum {V : Type*} [AddCommGroup V] [Module k V]
    {ι : Type*} (s : Finset ι) (f : ι → Mat k A N → V)
    (h : ∀ i, Lin (f i)) : Lin (fun x => ∑ i ∈ s, f i x) := by
  unfold Lin at h
  choose L e using h
  refine ⟨∑ i ∈ s, L i, ?_⟩
  intro x
  simp only [LinearMap.sum_apply,e]

theorem lin_scale {V : Type*} [AddCommGroup V] [Module k V]
    (r : k) {f : Mat k A N → V} (h : Lin f) : Lin (fun x => r • f x) := by
  obtain ⟨L,e⟩ := h
  refine ⟨r • L,?_⟩
  intro x
  rw [LinearMap.smul_apply,e]

theorem lin_matrix (f : Mat k A N → Mat k A N)
    (h : ∀ i j, Lin (fun x => f x i j)) : Lin f := by
  unfold Lin at h
  choose L e using h
  refine ⟨LinearMap.pi fun i => LinearMap.pi fun j => L i j,?_⟩
  intro x
  funext i j
  exact e i j x

theorem slot (m : Ops k A) (before after : List (Mat k A N)) (i j : Fin N) (w : List A) :
    Lin (fun x => contract m (before ++ [x] ++ after) i j w) := by
  induction before generalizing i w with
  | nil =>
    simp only [List.nil_append,List.cons_append,contract]
    apply lin_sum
    intro r
    exact ⟨(Finsupp.linearCombination k (fun c => contract m after r j (w++[c]))).comp
      (entry i r),fun _ => rfl⟩
  | cons b t ih =>
    simp only [List.cons_append,contract,Finsupp.linearCombination_apply,Finsupp.sum]
    apply lin_sum
    intro r
    apply lin_sum
    intro c
    exact lin_scale _ (ih r (w++[c]))

theorem unary_lin (m : Ops k A) (δ ε : Mat k A N) : Lin (diff m δ ε) := by
  apply lin_matrix
  intro i j
  unfold diff
  apply lin_sum
  intro r
  apply lin_sum
  intro s
  exact slot m _ _ i j []

theorem left_lin (m : Ops k A) (δ ε η y : Mat k A N) :
    Lin (fun x => comp m δ ε η x y) := by
  apply lin_matrix
  intro i j
  unfold comp
  apply lin_sum
  intro r
  apply lin_sum
  intro s
  apply lin_sum
  intro t
  have h := slot m (List.replicate r δ)
    (List.replicate s ε ++ [y] ++ List.replicate t η) i j []
  simpa only [List.append_assoc] using h

theorem right_lin (m : Ops k A) (δ ε η x : Mat k A N) :
    Lin (fun y => comp m δ ε η x y) := by
  apply lin_matrix
  intro i j
  unfold comp
  apply lin_sum
  intro r
  apply lin_sum
  intro s
  apply lin_sum
  intro t
  exact slot m _ _ i j []

#print axioms entry
#print axioms Lin
#print axioms lin_sum
#print axioms lin_scale
#print axioms lin_matrix
#print axioms slot
#print axioms unary_lin
#print axioms left_lin
#print axioms right_lin
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
