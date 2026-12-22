import HigherReconstruction.OddRoofSquarePrimitive
import HigherReconstruction.OddRoofGridAffine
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


def atWord (k : Type) [Field k] (Y : Fin n → Key I) : Inv k I n →ₗ[k] k :=
  (Finsupp.lapply Y).comp ((coordinates k (Key I) n).symm.toLinearMap.comp
    (Inv k I n).subtype)

omit [Fintype I] [DecidableEq I] in
theorem supported_iff (M : Key I → Prop) (z : Inv k I n) :
    Supported M z ↔ ∀ Y, ¬(∀ i, M (Y i)) → atWord k Y z = 0 := by
  constructor
  · intro h Y bad
    change coeffs z Y = 0
    by_contra ne
    exact bad (h Y (Finsupp.mem_support_iff.mpr ne))
  intro h Y hY i
  by_contra hi
  exact Finsupp.mem_support_iff.mp hY (h Y (fun u => hi (u i)))

def domain (k : Type) [Field k] (M : Key I → Prop) (n : ℕ) : Submodule k (Inv k I n) where
  carrier := {z | Supported M z}
  add_mem' := by
    intro x y hx hy
    apply (supported_iff M _).mpr
    intro Y hY
    rw [map_add,(supported_iff M x).mp hx Y hY,(supported_iff M y).mp hy Y hY,add_zero]
  smul_mem' := by
    intro a x hx
    apply (supported_iff M _).mpr
    intro Y hY
    rw [map_smul,(supported_iff M x).mp hx Y hY,smul_zero]
  zero_mem' := (supported_iff M 0).mpr (fun Y _ => map_zero _)

omit [Fintype I] [DecidableEq I] in
theorem prepend_mem {M : Key I → Prop} {t : Key I} {Y : Fin b → Key I}
    (ht : M t) (hY : ∀ i, M (Y i)) : ∀ i, M (prepend t Y i) := by
  intro i
  have h : prepend t Y i ∈ List.ofFn (prepend t Y) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  rw [prefix_list,List.mem_cons,List.mem_ofFn] at h
  rcases h with e | ⟨j,e⟩
  · rw [e]
    exact ht
  rw [← e]
  exact hY j

theorem additive_period (o : Weight.Labels I) (i j t : Key I)
    (hnz : Weight.entry t (pair o k i j) ≠ 0) :
    t.r = i.r+j.r := by
  have e := Plane.translated o k i j 0 0
  rw [rise_zero,rise_zero,zero_add,add_zero] at e
  by_contra a
  exact hnz (by rw [e,Plane.read,if_neg (Ne.symm a)])

def Closed (W : ℕ) (M : Key I → Prop) : Prop :=
  ∀ i j t : Key I, M i → M j → t.r = i.r+j.r → deg t = deg i+deg j →
    wt W t = wt W i + wt W j → M t

omit [Fintype I] in
theorem closed_polynomial (W : ℕ) : Closed W (fun t : Key I => 0 ≤ t.r) :=
  fun _ _ _ hi hj e _ _ => by omega

omit [Fintype I] in
theorem closed_positive (W : ℕ) : Closed W (fun t : Key I => 1 ≤ wt W t) := by
  intro i j t hi hj _ _ e
  omega

#print axioms supported_iff
#print axioms domain
#print axioms prepend_mem
#print axioms additive_period
#print axioms closed_polynomial
#print axioms closed_positive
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
