import HigherReconstruction.OddRoofPowerMixed
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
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

def join (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a+b)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr π σ)

def left (X : Fin (a+b) → A) (i : Fin a) := X (Fin.castAdd b i)
def right (X : Fin (a+b) → A) (i : Fin b) := X (Fin.natAdd a i)

theorem front (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (i : Fin a) :
    join π σ (Fin.castAdd b i) = Fin.castAdd b (π i) := by
  simp [join]

theorem back (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) (i : Fin b) :
    join π σ (Fin.natAdd a i) = Fin.natAdd a (σ i) := by
  simp [join]

theorem join_left (X : Fin (a+b) → A) (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) :
    left (X ∘ join π σ) = left X ∘ π := by
  funext i
  simp only [left,Function.comp_apply,front]

theorem join_right (X : Fin (a+b) → A) (π : Equiv.Perm (Fin a)) (σ : Equiv.Perm (Fin b)) :
    right (X ∘ join π σ) = right X ∘ σ := by
  funext i
  simp only [right,Function.comp_apply,back]

theorem left_take (X : Fin (a+b) → A) :
    List.ofFn (left X) = (List.ofFn X).take a := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem right_drop (X : Fin (a+b) → A) :
    List.ofFn (right X) = (List.ofFn X).drop a := by
  refine List.ext_getElem (by simp) ?_
  intro i _ _
  rw [List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem extract_join (τ : Equiv.Perm (Fin (a+b))) (π : Equiv.Perm (Fin a))
    (σ : Equiv.Perm (Fin b)) :
    extract a (τ * join π σ) = extract a τ := by
  change ((List.ofFn (τ ∘ join π σ)).take a).toFinset = _
  rw [extract,← left_take,← left_take,join_left]
  ext i
  simp only [List.mem_toFinset]
  exact (π.ofFn_comp_perm (left τ)).mem_iff

theorem join_injective {π σ : Equiv.Perm (Fin a)} {μ ν : Equiv.Perm (Fin b)}
    (h : join π μ = join σ ν) : π = σ ∧ μ = ν := by
  constructor
  · apply Equiv.ext
    intro i
    have e := Equiv.congr_fun h (Fin.castAdd b i)
    simpa [front] using e
  apply Equiv.ext
  intro i
  have e := Equiv.congr_fun h (Fin.natAdd a i)
  simpa [back] using e

#print axioms join_left
#print axioms join_right
#print axioms left_take
#print axioms right_drop
#print axioms extract_join
#print axioms join_injective
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
