import HigherReconstruction.OddRoofGridTest
/-! A weighted inversion count for reordering an ordered list of
suspended monomials. A transposition of adjacent labels reverses
precisely the comparison of those labels. -/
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

def tick (d : Fin n → ℤ) (π : Equiv.Perm (Fin n)) (i j : Fin n) : ℤ :=
  if i < j ∧ π j < π i then d (π i) * d (π j) else 0

def inversions (d : Fin n → ℤ) (π : Equiv.Perm (Fin n)) :=
  ∑ i, ∑ j, tick d π i j

theorem off_pair (u v a b : Fin n) (h : v.val = u.val+1)
    (ha : ¬ (a=u ∧ b=v)) (hb : ¬ (a=v ∧ b=u)) :
    swap u v b < swap u v a ↔ b < a := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

theorem swap_signals (d : Fin n → ℤ) (π : Equiv.Perm (Fin n))
    (u v : Fin n) (h : v.val=u.val+1) (i j : Fin n) :
    tick d π i j - tick (d ∘ swap u v) (swap u v * π) i j =
      (if i = π.symm u then if j = π.symm v then
        if π.symm u < π.symm v then -(d u*d v) else 0 else 0 else 0) +
      (if i = π.symm v then if j = π.symm u then
        if π.symm v < π.symm u then d v*d u else 0 else 0 else 0) := by
  have hl : u < v := by omega
  have ne := hl.ne
  by_cases hu : i = π.symm u ∧ j = π.symm v
  · obtain ⟨rfl,rfl⟩ := hu
    simp [tick,Perm.mul_apply,ne,hl,hl.not_gt]
    split <;> simp
  by_cases hv : i = π.symm v ∧ j = π.symm u
  · obtain ⟨rfl,rfl⟩ := hv
    simp [tick,Perm.mul_apply,ne,hl,hl.not_gt]
  have hm : ¬(π i=u ∧ π j=v) := fun a => hu ⟨π.eq_symm_apply.mpr a.1,π.eq_symm_apply.mpr a.2⟩
  have hn : ¬(π i=v ∧ π j=u) := fun a => hv ⟨π.eq_symm_apply.mpr a.1,π.eq_symm_apply.mpr a.2⟩
  simp only [tick,Perm.mul_apply,Function.comp_apply,Equiv.swap_apply_self,
    off_pair u v _ _ h hm hn,sub_self]
  split_ifs <;> simp_all

#print axioms off_pair
#print axioms swap_signals
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
