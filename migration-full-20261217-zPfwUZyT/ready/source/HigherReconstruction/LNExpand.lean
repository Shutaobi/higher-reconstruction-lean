import HigherReconstruction.LNMatrix
/-! The first and second Taylor components of the *same* functor on
the two selected marked slots. Deconcatenation distinguishes whether
the two marks land in one block or two, so the second component is
computed rather than postulated as a correction. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

def slot (F : List A → Letters k B) (δ ε x : Mat k A N) : Mat k B N :=
  fun i j => taylor F (splice δ ε x i j)

def doubleSlot (F : List A → Letters k B) (δ ε η x y : Mat k A N) : Mat k B N :=
  fun i j => taylor F (twice δ ε η x y i j)

variable {δ ε η : Mat k A N} (F : List A → Letters k B)

theorem expand_slot (d : Upper δ) (e : Upper ε) (x : Mat k A N) (i j : Fin N) :
    expand F (splice δ ε x i j) =
      splice (image F δ) (image F ε) (slot F δ ε x) i j := by
  have D := image_upper δ F d
  have E := image_upper ε F e
  refine same_variation (D:=fun i j => expand F (splice δ ε x i j))
    (triangular _ E) (triangular _ D) ?_ (splice_split D E _) ?_ i j
  · intro a b
    change (deconcat.comp (expand F)) (splice δ ε x a b) = _
    rw [expand_is_coalgebra,LinearMap.comp_apply,splice_split d e x a b]
    simp only [map_sum,map_add,TensorProduct.map_tmul,expansion δ d F,expansion ε e F]
  · intro a b
    rw [splice_read D E]
    exact LinearMap.congr_fun (corestrict_expand F) _

theorem expand_double (d : Upper δ) (e : Upper ε) (z : Upper η) (x y : Mat k A N)
    (i j : Fin N) :
    expand F (twice δ ε η x y i j) =
      twice (image F δ) (image F ε) (image F η) (slot F δ ε x) (slot F ε η y) i j +
      splice (image F δ) (image F η) (doubleSlot F δ ε η x y) i j := by
  have D := image_upper δ F d
  have E := image_upper ε F e
  have Z := image_upper η F z
  rw [add_comm,← sub_eq_iff_eq_add]
  refine same_variation
    (D:=fun a b => expand F (twice δ ε η x y a b) -
      twice (image F δ) (image F ε) (image F η) (slot F δ ε x) (slot F ε η y) a b)
    (triangular _ Z) (triangular _ D) ?_ (splice_split D Z _) ?_ i j
  · intro a b
    rw [map_sub,twice_split D E Z]
    have t := LinearMap.congr_fun (expand_is_coalgebra F) (twice δ ε η x y a b)
    rw [LinearMap.comp_apply,LinearMap.comp_apply,twice_split d e z] at t
    rw [t]
    simp only [map_sum,map_add,TensorProduct.map_tmul,expansion δ d F,expansion η z F,
      expand_slot F d e,expand_slot F e z,TensorProduct.sub_tmul,TensorProduct.tmul_sub,
      Finset.sum_sub_distrib]
    abel
  · intro a b
    rw [splice_read D Z,map_sub,twice_read,sub_zero]
    exact LinearMap.congr_fun (corestrict_expand F) _

#print axioms expand_slot
#print axioms expand_double

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
