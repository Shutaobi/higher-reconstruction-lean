import HigherReconstruction.OddRoofPowerJoin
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


theorem same_left (d : Fin (a+b) → ℤ) (π : Equiv.Perm (Fin a))
    (σ : Equiv.Perm (Fin b)) (i j : Fin a) :
    tick d (join π σ) (Fin.castAdd b i) (Fin.castAdd b j) =
      tick (left d) π i j := by
  simp only [tick,front,left,Fin.lt_def,Fin.coe_castAdd]

theorem same_right (d : Fin (a+b) → ℤ) (π : Equiv.Perm (Fin a))
    (σ : Equiv.Perm (Fin b)) (i j : Fin b) :
    tick d (join π σ) (Fin.natAdd a i) (Fin.natAdd a j) =
      tick (right d) σ i j := by
  simp [tick,back,right]

theorem mixed_left (d : Fin (a+b) → ℤ) (π : Equiv.Perm (Fin a))
    (σ : Equiv.Perm (Fin b)) (i : Fin a) (j : Fin b) :
    tick d (join π σ) (Fin.castAdd b i) (Fin.natAdd a j) = 0 := by
  rw [tick,front,back,if_neg]
  simp only [Fin.lt_def,Fin.coe_natAdd,Fin.coe_castAdd]
  omega

theorem mixed_right (d : Fin (a+b) → ℤ) (π : Equiv.Perm (Fin a))
    (σ : Equiv.Perm (Fin b)) (i : Fin b) (j : Fin a) :
    tick d (join π σ) (Fin.natAdd a i) (Fin.castAdd b j) = 0 := by
  rw [tick,front,back,if_neg]
  simp only [Fin.lt_def,Fin.coe_natAdd,Fin.coe_castAdd]
  omega

theorem join_inv (d : Fin (a+b) → ℤ) (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) :
    inversions d (join π σ) = inversions (left d) π + inversions (right d) σ := by
  rw [inversions,Fin.sum_univ_add]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_add]
    simp only [same_left,mixed_left,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add]
  simp only [same_right,mixed_right,sum_const_zero,zero_add]

omit [Fintype I] [DecidableEq I] in
theorem join_sign (k : Type) [Field k] (X : Fin (a+b) → Key I)
    (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) :
    orientation k X (join π σ) =
      orientation k (left X) π * orientation k (right X) σ := by
  rw [orientation,join_inv,Weight.sign_sum]
  rfl

#print axioms same_left
#print axioms same_right
#print axioms mixed_left
#print axioms mixed_right
#print axioms join_inv
#print axioms join_sign
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
