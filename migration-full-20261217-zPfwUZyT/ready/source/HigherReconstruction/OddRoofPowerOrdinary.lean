import HigherReconstruction.OddRoofPowerIndependent
import HigherReconstruction.OddRoofPowerMaps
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

variable [CharZero k]

/-- Fix W=2 solely as a finite enumeration device, with no positivity premise.
source_independent proves this operator is unchanged for any W>1. -/
def ordinary (R : Table P) (o : Weight.Labels I) (n : ℕ) :=
  sourceRead (W:=2) (by decide) R o n

theorem ordinary_at (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (X : Fin n → Key I) :
    RHS hw (average R) o X = ordinary R o n (polarized k X) := by
  rw [rhs,ordinary,source_independent hw (show 1 < 2 by decide)]

theorem word_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (D : Key I → Prop)
    (n : ℕ) (w : List (E P)) :
    (∀ X : Fin n → Key I, (∀ i, D (X i)) →
      LHS (average R) X w = RHS hw (average R) o X w) ↔
    (∀ z : Inv k I n, Supported D z → targetSum R n z w = ordinary R o n z w) := by
  simp only [targetSum_at,ordinary_at hw]
  let e := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
  exact on_tensors D (e.comp (targetSum R n)) (e.comp (ordinary R o n))

/-- The polynomial Stokes test on both aerial and ground exponents,
expressed directly on all signed fixed tensors with polynomial support. -/
theorem polynomial_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    (∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 0 ≤ (X i).r) → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → LHS (average R) X w = RHS hw (average R) o X w) ↔
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum R n z w = ordinary R o n z w) := by
  constructor
  · intro h n z hz w hW
    exact (word_iff hw R o (fun j => 0 ≤ j.r) n w).mp
      (fun X hX => h X hX w hW) z hz
  intro h n X hX w hW
  exact (word_iff hw R o (fun j => 0 ≤ j.r) n w).mpr
    (fun z hz => h z hz w hW) X hX

#print axioms ordinary_at
#print axioms word_iff
#print axioms polynomial_iff
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
