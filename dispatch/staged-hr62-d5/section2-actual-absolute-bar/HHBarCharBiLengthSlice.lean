import HigherReconstruction.HHBarCharBiLengthTop

/-! The actual fixed-length slice of the same algebraic bar word space.
The projection is a support filter, not a truncation of any cochain.
On the quotient of consecutive length steps only the unary term survives. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k]

def exactLengthIndices (A : Type*) (n : ℕ) : Set (FreeMonoid A) :=
  {w | (FreeMonoid.toList w).length = n}

def exactLengthWords (k A : Type*) [Field k] (n : ℕ) : Submodule k (V k A) :=
  Finsupp.supported k k (exactLengthIndices A n)

def lengthRead (n : ℕ) : V k A →ₗ[k] ↥(exactLengthWords k A n) := by
  letI : DecidablePred (· ∈ exactLengthIndices A n) := fun w => Nat.decEq (FreeMonoid.toList w).length n
  exact Finsupp.restrictDom k k (exactLengthIndices A n)

def lengthPick (n : ℕ) : Op k A :=
  (exactLengthWords k A n).subtype.comp (lengthRead n)

theorem lengthPick_coeff (n : ℕ) (x : V k A) (w : FreeMonoid A) :
    lengthPick n x w = if (FreeMonoid.toList w).length = n then x w else 0 := rfl

theorem lengthPick_word (n : ℕ) (w : List A) :
    lengthPick n (word (k:=k) w) = if w.length = n then word w else 0 := by
  by_cases h : w.length = n
  · rw [if_pos h]
    exact Finsupp.filter_single_of_pos (fun v : FreeMonoid A => (FreeMonoid.toList v).length = n)
      (a := FreeMonoid.ofList w) h
  · rw [if_neg h]
    exact Finsupp.filter_single_of_neg (fun v : FreeMonoid A => (FreeMonoid.toList v).length = n)
      (a := FreeMonoid.ofList w) h

theorem lengthPick_supported (n : ℕ) (x : V k A) :
    lengthPick n x ∈ exactLengthWords k A n :=
  (lengthRead n x).property

theorem lengthPick_fixed {n : ℕ} {x : V k A} (hx : x ∈ exactLengthWords k A n) :
    lengthPick n x = x := by
  apply Finsupp.ext
  intro i
  rw [lengthPick_coeff]
  by_cases hi : (FreeMonoid.toList i).length = n
  · rw [if_pos hi]
  · exact (if_neg hi).trans (((Finsupp.mem_supported' k x).mp hx i hi).symm)

theorem lengthPick_lower_zero {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A (n+1)) :
    lengthPick (n+2) x = 0 := by
  apply Finsupp.ext
  intro i
  rw [lengthPick_coeff]
  by_cases hi : (FreeMonoid.toList i).length = n+2
  · rw [if_pos hi]
    exact (Finsupp.mem_supported' k x).mp hx i (by
      change ¬ (FreeMonoid.toList i).length ≤ n+1
      omega)
  · exact if_neg hi

theorem lengthPick_remainder {n : ℕ} {x : V k A} (hx : x ∈ upperWords k A (n+2)) :
    x - lengthPick (n+2) x ∈ upperWords k A (n+1) := by
  refine (Finsupp.mem_supported' k _).mpr (fun i hi => ?_)
  change ¬ (FreeMonoid.toList i).length ≤ n+1 at hi
  rw [Finsupp.sub_apply,lengthPick_coeff]
  by_cases ht : (FreeMonoid.toList i).length = n+2
  · rw [if_pos ht,sub_self]
  · have hz : x i = 0 := (Finsupp.mem_supported' k x).mp hx i (by
      change ¬ (FreeMonoid.toList i).length ≤ n+2
      omega)
    rw [if_neg ht,sub_zero,hz]

variable {g : A → ℤ}

theorem lengthPick_bd_top (D : RawDG k g) {n : ℕ} {x : V k A}
    (hx : x ∈ upperWords k A (n+2)) :
    lengthPick (n+2) (bd D x) = -lengthPick (n+2) (unaryBar D x) := by
  have h := lengthPick_lower_zero (algebraicBarTop_unary D hx)
  rw [map_add] at h
  calc
    _ = (lengthPick (n+2) (bd D x) + lengthPick (n+2) (unaryBar D x)) -
        lengthPick (n+2) (unaryBar D x) := (add_sub_cancel_right _ _).symm
    _ = _ := by rw [h,zero_sub]

#print axioms lengthPick_word
#print axioms lengthPick_fixed
#print axioms lengthPick_lower_zero
#print axioms lengthPick_remainder
#print axioms lengthPick_bd_top
end HigherReconstruction.Characteristic.DiagonalBar
