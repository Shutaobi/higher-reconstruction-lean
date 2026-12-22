import HigherReconstruction.OddRoofSymFlip
import Mathlib.Order.Fin.Basic
import Mathlib.Order.WellFounded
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


theorem has_inversion (π : Equiv.Perm (Fin n)) (h : π ≠ 1) :
    ∃ u v : Fin n, v.val = u.val+1 ∧ π.symm v < π.symm u := by
  by_contra! e
  have m : StrictMono π.symm := by
    cases n with
    | zero => intro i; exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      exact lt_of_le_of_ne (e i.castSucc i.succ rfl)
        (π.symm.injective.ne (Fin.castSucc_lt_succ i).ne)
  apply h
  ext i
  have hm : π.symm (π i) = π i := le_antisymm m.apply_le m.le_apply
  simpa using congrArg Fin.val hm.symm

def distance (π : Equiv.Perm (Fin n)) : ℕ :=
  (inversions (fun _ => 1) π).toNat

theorem decrease (π : Equiv.Perm (Fin n)) (u v : Fin n) (h : v.val=u.val+1)
    (e : π.symm v < π.symm u) : distance (swap u v * π) < distance π := by
  have j := inversion_jump (fun _ => 1) π u v h
  simp only [if_neg e.not_gt,mul_one] at j
  change inversions (fun _ => 1) π - inversions (fun _ => 1) (swap u v * π) = 1 at j
  have l : 0 ≤ inversions (fun _ => 1) (swap u v * π) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    unfold tick
    split <;> norm_num
  unfold distance
  omega

theorem adjacent_induction {C : Equiv.Perm (Fin n) → Prop}
    (base : C 1)
    (step : ∀ π : Equiv.Perm (Fin n), ∀ u v : Fin n,
      v.val = u.val+1 → C (swap u v * π) → C π)
    (π : Equiv.Perm (Fin n)) : C π := by
  suffices s : ∀ m : ℕ, ∀ σ : Equiv.Perm (Fin n), distance σ ≤ m → C σ from
    s (distance π) π le_rfl
  intro m
  induction m with
  | zero =>
    intro σ h
    by_cases e : σ = 1
    · exact e.symm ▸ base
    obtain ⟨u,v,hv,hp⟩ := has_inversion σ e
    have := decrease σ u v hv hp
    omega
  | succ m ih =>
    intro σ h
    by_cases e : σ = 1
    · exact e.symm ▸ base
    obtain ⟨u,v,hv,hp⟩ := has_inversion σ e
    have := decrease σ u v hv hp
    exact step σ u v hv (ih _ (by omega))

#print axioms has_inversion
#print axioms decrease
#print axioms adjacent_induction
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
