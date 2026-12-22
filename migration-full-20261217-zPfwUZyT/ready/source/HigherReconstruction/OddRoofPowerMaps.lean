import HigherReconstruction.OddRoofPowerSpan
import HigherReconstruction.OddRoofPowerSum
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

/-- The monomial-grid equations on labels D are equivalent to equality of the
two linear corestrictions on every tensor with actual coordinate support in D. -/
theorem restricted_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (D : Key I → Prop) (n : ℕ) :
    (∀ X : Fin n → Key I, (∀ i, D (X i)) →
      LHS (average R) X = RHS hw (average R) o X) ↔
    (∀ z : Inv k I n, Supported D z → targetSum R n z = sourceRead hw R o n z) := by
  simp only [summed_equation]
  exact on_tensors D _ _

theorem maps_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (n : ℕ) :
    (∀ X : Fin n → Key I, LHS (average R) X = RHS hw (average R) o X) ↔
      targetSum R n = sourceRead hw R o n := by
  have h := restricted_iff hw R o (fun _ => True) n
  simp only [Supported,implies_true,true_implies] at h
  exact h.trans ⟨LinearMap.ext,fun e z => LinearMap.congr_fun e z⟩

theorem test_iff_supported (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    Test hw (average R) o ↔ ∀ {n : ℕ} (z : Inv k I n),
      Supported (fun j => 1 ≤ Weight.wt W j) z →
      targetSum R n z = sourceRead hw R o n z := by
  constructor
  · intro h n
    exact (restricted_iff hw R o (fun j => 1 ≤ Weight.wt W j) n).mp (@h n)
  intro h n
  exact (restricted_iff hw R o (fun j => 1 ≤ Weight.wt W j) n).mpr (@h n)

theorem test_from_maps (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (h : ∀ n, targetSum R n = sourceRead hw R o n) : Test hw (average R) o := by
  rw [test_iff_supported]
  intro n z _
  rw [h]

#print axioms restricted_iff
#print axioms maps_iff
#print axioms test_iff_supported
#print axioms test_from_maps
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
