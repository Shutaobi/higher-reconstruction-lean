import HigherReconstruction.OddRoofSpinSlots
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

theorem front_front (a : ℕ) (j : Fin (1+b)) (d : Fin (a+b) → ℤ) (i l : Fin a) :
    tick d (spin a j) (Fin.castAdd b i) (Fin.castAdd b l) = 0 := by
  rw [tick,if_neg]
  simp only [Fin.lt_def,Fin.coe_castAdd,spin_front]
  omega

theorem back_back (a : ℕ) (j : Fin (1+b)) (d : Fin (a+b) → ℤ) (i l : Fin b) :
    tick d (spin a j) (Fin.natAdd a i) (Fin.natAdd a l) = 0 := by
  rw [tick,if_neg]
  simp only [Fin.lt_def,Fin.coe_natAdd,spin_back]
  split_ifs <;> omega

theorem back_front (a : ℕ) (j : Fin (1+b)) (d : Fin (a+b) → ℤ) (i : Fin b) (l : Fin a) :
    tick d (spin a j) (Fin.natAdd a i) (Fin.castAdd b l) = 0 := by
  rw [tick,if_neg]
  simp only [Fin.lt_def,Fin.coe_natAdd,Fin.coe_castAdd]
  omega

theorem front_back (a : ℕ) (j : Fin (1+b)) (d : Fin (a+b) → ℤ) (i : Fin a) (l : Fin b) :
    tick d (spin a j) (Fin.castAdd b i) (Fin.natAdd a l) =
      blockAt a j d i * (if l.val < j.val then eraseAt a j d l else 0) := by
  rw [tick,mul_ite,mul_zero]
  apply if_congr _ rfl rfl
  simp only [Fin.lt_def,Fin.coe_natAdd,Fin.coe_castAdd,spin_front,spin_back]
  split_ifs <;> omega

theorem spin_inv (a : ℕ) (j : Fin (1+b)) (d : Fin (a+b) → ℤ) :
    inversions d (spin a j) =
      (∑ i, blockAt a j d i) *
      (∑ l : Fin b, if l.val < j.val then eraseAt a j d l else 0) := by
  rw [inversions,Fin.sum_univ_add,sum_mul]
  have e (i : Fin b) :
      ∑ l, tick d (spin a j) (Fin.natAdd a i) l = 0 := by
    rw [Fin.sum_univ_add]
    simp only [back_front,back_back,sum_const_zero,zero_add]
  simp only [e,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro i _
  rw [Fin.sum_univ_add,mul_sum]
  simp only [front_front,front_back,sum_const_zero,zero_add]

#print axioms front_front
#print axioms back_back
#print axioms back_front
#print axioms front_back
#print axioms spin_inv
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
