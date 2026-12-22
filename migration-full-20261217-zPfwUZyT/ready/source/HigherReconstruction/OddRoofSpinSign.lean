import HigherReconstruction.OddRoofSpinCross
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace Sym
open Equiv
variable {n : ℕ} {i j u₀ v₀ : Fin n} {π : Equiv.Perm (Fin n)}
  {d : Fin n → ℤ} {X : Fin n → Key I} {R : Table P}


namespace Power
variable {A V : Type} [AddCommGroup V] [Module k V]

namespace Slice
variable {a b : ℕ}

/-- Sum of the shifted degrees strictly before the replacement; the suffix
has b slots after the pair is removed. -/
def lead (j : Fin (1+b)) (X : Fin (2+b) → Key I) : ℤ :=
  ∑ i : Fin b, if i.val < j.val then deg (X ⟨i.val,by omega⟩)-1 else 0

omit [Fintype I] [DecidableEq I] in
theorem lead_eq (j : Fin (1+b)) (X : Fin (2+b) → Key I) :
    (∑ i : Fin b, if i.val < j.val then shifts (eraseAt 2 j X) i else 0) = lead j X := by
  apply sum_congr rfl
  intro i _
  by_cases h : i.val < j.val
  · rw [if_pos h,if_pos h,shifts,eraseAt_val]
    simp only [h,↓reduceIte]
  rw [if_neg h,if_neg h]

omit [Fintype I] [DecidableEq I] in
theorem spin_weight (k : Type) [Field k] (a : ℕ) (j : Fin (1+b)) (X : Fin (a+b) → Key I) :
    orientation k X (spin a j) = Weight.χ k
      ((∑ i, shifts (left (X ∘ spin a j)) i) *
      (∑ l : Fin b, if l.val < j.val then shifts (right (X ∘ spin a j)) l else 0)) := by
  rw [orientation,spin_inv]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem spin_two (k : Type) [Field k] (j : Fin (1+b)) (X : Fin (2+b) → Key I) :
    orientation k X (spin 2 j) = Weight.χ k
      ((deg (blockAt 2 j X 0)-1 + (deg (blockAt 2 j X 1)-1))*lead j X) := by
  rw [spin_weight,Fin.sum_univ_two,← lead_eq]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem spin_one (k : Type) [Field k] (j : Fin (1+b)) (X : Fin (2+b) → Key I) (t : Key I) :
    orientation k (prepend t (eraseAt 2 j X)) (spin 1 j)⁻¹ =
      Weight.χ k ((deg t-1)*lead j X) := by
  have e := orientation_inverse k (replaceAt 2 j X t) (spin 1 j)
  rw [replaceAt_word,spin_weight,replaceAt_word,prefix_left,prefix_right,
    Fintype.sum_unique,lead_eq] at e
  exact e

omit [Fintype I] [DecidableEq I] in
theorem spin_sign (k : Type) [Field k] (j : Fin (1+b)) (X : Fin (2+b) → Key I) (t : Key I)
    (h : deg t = deg (blockAt 2 j X 0)+deg (blockAt 2 j X 1)) :
    orientation k X (spin 2 j) *
      orientation k (prepend t (eraseAt 2 j X)) (spin 1 j)⁻¹ = Weight.χ k (lead j X) := by
  rw [spin_two,spin_one,← Weight.sign_sum]
  apply Weight.sign_congr
  have e : (deg (blockAt 2 j X 0)-1 + (deg (blockAt 2 j X 1)-1))*lead j X +
      (deg t-1)*lead j X = lead j X + 2 * ((deg t-2)*lead j X) := by
    rw [h]
    ring
  rw [e]
  omega

#print axioms lead_eq
#print axioms spin_weight
#print axioms spin_two
#print axioms spin_one
#print axioms spin_sign
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
