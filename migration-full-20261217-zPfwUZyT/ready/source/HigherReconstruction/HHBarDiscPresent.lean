import HigherReconstruction.HHBarDiscSymmetric
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.List.OfFn
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Ordered representatives for the symmetric polynomials in a single
arity. Finite even when the power series has unbounded support. -/

namespace Smith
variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

theorem multiset_ind (a : Fin n → I) :
    (↑(List.ofFn a) : Multiset I).toFinsupp = ind a := by
  induction n with
  | zero => simp [ind]
  | succ n ih =>
    have c (x : I) (l : List I) : (↑(x::l) : Multiset I) = {x} + (l:Multiset I) := rfl
    rw [List.ofFn_succ,c,
      Multiset.toFinsupp_add,ih,Multiset.toFinsupp_singleton]
    unfold ind
    rw [Fin.sum_univ_succ]

theorem represent (α : I →₀ ℕ) (e : α.degree=n) :
    ∃ a : Fin n → I, ind a = α := by
  let v := α.toMultiset.toList
  have hv : v.length=n := by
    rw [← e]
    change α.toMultiset.toList.length = _
    rw [Multiset.length_toList,Finsupp.card_toMultiset]
    rfl
  rw [← hv]
  refine ⟨v.get,?_⟩
  rw [← multiset_ind,List.ofFn_get]
  exact (congrArg Multiset.toFinsupp (Multiset.coe_toList _)).trans
    (Finsupp.toMultiset_toFinsupp α)

def layer (I : Type*) [DecidableEq I] [Fintype I] (n : ℕ) : Finset (I →₀ ℕ) :=
  Finset.univ.image (ind (I:=I) (n:=n))

theorem in_layer {α : I →₀ ℕ} : α ∈ layer I n ↔ α.degree = n := by
  constructor
  · intro h
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact ind_degree _
  · intro h
    obtain ⟨a,ha⟩ := represent α h
    exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,ha⟩

def representative (α : ↥(layer I n)) : Fin n → I :=
  Classical.choose (represent α.val (in_layer.mp α.property))

theorem represents (α : ↥(layer I n)) : ind (representative α) = α.val :=
  Classical.choose_spec (represent α.val (in_layer.mp α.property))

end Smith

#print axioms Smith.in_layer
#print axioms Smith.represents
end HigherReconstruction.Characteristic.Unfold
