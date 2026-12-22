import HigherReconstruction.LLTail
import HigherReconstruction.DiagonalSelectedConeAttachment
/-! The off-diagonal row at a selected head, with *all* Taylor orders
along the true, already-twisted tail. No independent row map or
per-summand truncation. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

abbrev Row (k : Type u) [Field k] (A : Type v) (N : ℕ) := Fin N → Letters k A

variable (F : List A → Letters k B) (ε : Mat k A N)

/-- The linearized functor at a head with zero twist, on a whole
suffix. The coefficient at j sums over every path through ε. -/
def onRow : Row k A N →ₗ[k] Row k B N where
  toFun z j := ∑ v, taylor F (letter (z v) * paths ε v j)
  map_add' x y := by
    funext j
    simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,map_smul,smul_mul_assoc,Finset.smul_sum]

theorem onRow_apply (z : Row k A N) (j : Fin N) :
    onRow F ε z j = ∑ v, taylor F (letter (z v) * paths ε v j) := rfl

variable (S : List (Fin N)) (δ : Mat k A N) (i : Fin N)

theorem adj (q : Closed (i::S) δ) (h : Upper δ) (v : Fin N) :
    offRow δ i S v = δ i v := by
  by_cases bv : v ≤ i
  · simp [offRow,h i v bv]
  have pv := lt_of_not_ge bv
  by_cases hv : v ∈ S
  · exact offRow_at δ i v S hv pv
  · have n : v ∉ i::S := by simp [hv,pv.ne']
    rw [offRow,if_neg (by simp [hv]),q i (by simp) v n]

theorem whole_head (p : Closed S δ) (q : Closed (i::S) δ) (h : Upper δ) :
    image F δ i = onRow F (keep S δ) (offRow δ i S) := by
  funext j
  rw [image,step δ h i j,map_add,map_sum,onRow_apply]
  have val : taylor F (if i = j then (1 : Words k A) else 0) = 0 := by
    split
    · rw [← word_nil,taylor_word]
    · exact map_zero _
  rw [val,zero_add]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S
  · rw [kept_paths S δ p v j hv,adj S δ i q h]
  · rw [← adj S δ i q h v,offRow,if_neg (by simp [hv]),map_zero,zero_mul,zero_mul]

theorem actual_offRow (p : Closed S δ) (q : Closed (i::S) δ) (h : Upper δ) :
    offRow (image F δ) i S = onRow F (keep S δ) (offRow δ i S) := by
  rw [← whole_head F S δ i p q h]
  exact funext fun v => adj S _ i (image_closed _ _ q F) (image_upper δ F h) v

#print axioms actual_offRow

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
