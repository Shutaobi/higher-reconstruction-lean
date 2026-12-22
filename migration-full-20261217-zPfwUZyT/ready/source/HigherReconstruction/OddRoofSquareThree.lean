import HigherReconstruction.OddRoofSpinRaw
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

namespace Bar
namespace Square

def ab : Cuts 2 1 := ⟨1,by constructor <;> decide⟩
def ac : Cuts 2 1 := ⟨swap 1 2,by constructor <;> decide⟩
def bc : Cuts 2 1 := ⟨swap 0 1 * swap 1 2,by constructor <;> decide⟩

theorem ab_ac : ab ≠ ac := by
  intro h
  exact (show ab.val 1 ≠ ac.val 1 by decide) (congrArg (fun t : Cuts 2 1 => t.val 1) h)

theorem ab_bc : ab ≠ bc := by
  intro h
  have e := congrArg (fun t : Cuts 2 1 => t.val 0) h
  have e₁ : ab.val 0 = 0 := rfl
  have e₂ : bc.val 0 = 1 := by decide
  exact (show (0:Fin 3) ≠ 1 by decide) (e₁.symm.trans (e.trans e₂))

theorem ac_bc : ac ≠ bc := by
  intro h
  have e := congrArg (fun t : Cuts 2 1 => t.val 0) h
  have e₁ : ac.val 0 = 0 := by decide
  have e₂ : bc.val 0 = 1 := by decide
  exact (show (0:Fin 3) ≠ 1 by decide) (e₁.symm.trans (e.trans e₂))

theorem three : (univ : Finset (Cuts 2 1)) = {ab,ac,bc} := by
  symm
  apply eq_of_subset_of_card_le (subset_univ _)
  rw [card_insert_of_notMem (by simp [ab_ac,ab_bc]),card_insert_of_notMem (by simp [ac_bc]),
    card_singleton,card_univ,fixed_size]
  decide

theorem sum_three {B : Type} [AddCommMonoid B] (f : Cuts 2 1 → B) :
    (∑ t, f t) = f ab + f ac + f bc := by
  rw [three,sum_insert (by simp [ab_ac,ab_bc]),sum_insert (by simp [ac_bc]),sum_singleton,add_assoc]

omit [Fintype I] [DecidableEq I] in
theorem phase_swap (k : Type) [Field k] (X : Fin 3 → Key I)
    (i j : Fin 3) (h : j.val=i.val+1) :
    orientation k X (swap i j) = Weight.χ k ((deg (X i)-1)*(deg (X j)-1)) := by
  rw [orient_swap k X (swap i j) i j h,swap_mul_self,orient_id,mul_one]

omit [Fintype I] [DecidableEq I] in
theorem phase_bc (k : Type) [Field k] (X : Fin 3 → Key I) :
    orientation k X bc.val = Weight.χ k ((deg (X 0)-1)*(deg (X 1)-1)) *
      Weight.χ k ((deg (X 0)-1)*(deg (X 2)-1)) := by
  change orientation k X (swap 0 1 * swap 1 2) = _
  rw [orientation_mul,phase_swap k X 0 1 rfl,phase_swap k _ 1 2 rfl,
      Function.comp_apply,swap_apply_right,Function.comp_apply,
      show swap (0:Fin 3) 1 2 = 2 by decide]

#print axioms ab_ac
#print axioms ab_bc
#print axioms ac_bc
#print axioms three
#print axioms sum_three
#print axioms phase_swap
#print axioms phase_bc
end Square
end Bar
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
