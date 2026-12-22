import HigherReconstruction.OddRoofSymCross
/-! The graded permutation coefficient. Its adjacent transposition
law uses only the actual parity of the suspended monomial labels. -/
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

theorem inversion_jump (d : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (u v : Fin n) (h : v.val=u.val+1) :
    inversions d π - inversions (d ∘ swap u v) (swap u v * π) =
      if π.symm u < π.symm v then -(d u*d v) else d u*d v := by
  have ne : π.symm u ≠ π.symm v := π.symm.injective.ne (by omega)
  simp only [inversions,← sum_sub_distrib,swap_signals d π u v h,sum_add_distrib]
  rw [sum_comm,sum_comm (s:=univ) (t:=univ)
    (f:=fun i j => if i=π.symm v then if j=π.symm u then
      if π.symm v < π.symm u then d v * d u else 0 else 0 else 0)]
  rcases lt_or_gt_of_ne ne with e|e
  · simp [e,e.not_gt]
  simp [e,e.not_gt,mul_comm]

theorem total_swap (k : Type) [Field k] (d : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (u v : Fin n) (h : v.val=u.val+1) :
    Weight.χ k (inversions d π) = Weight.χ k (d u*d v) *
      Weight.χ k (inversions (d ∘ swap u v) (swap u v * π)) := by
  have e := inversion_jump d π u v h
  rw [← Weight.sign_sum]
  apply Weight.sign_congr
  split at e <;> omega

def shifts (X : Fin n → Key I) (i : Fin n) := deg (X i)-1

def orientation (k : Type) [Field k] (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :=
  Weight.χ k (inversions (shifts X) π)

omit [Fintype I] [DecidableEq I] in
theorem orient_swap (k : Type) [Field k] (X : Fin n → Key I) (π : Equiv.Perm (Fin n))
    (u v : Fin n) (h : v.val=u.val+1) :
    orientation k X π = Weight.χ k ((deg (X u)-1)*(deg (X v)-1)) *
      orientation k (X ∘ swap u v) (swap u v * π) :=
  total_swap k (shifts X) π u v h

omit [Fintype I] [DecidableEq I] in
theorem orient_id (k : Type) [Field k] (X : Fin n → Key I) :
    orientation k X 1 = 1 := by
  have e (i j : Fin n) : tick (shifts X) 1 i j = 0 := by
    simp [tick,show ¬ (i < j ∧ j < i) from by omega]
  simp [orientation,inversions,e,Weight.χ]

#print axioms inversion_jump
#print axioms total_swap
#print axioms orient_swap
#print axioms orient_id
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
