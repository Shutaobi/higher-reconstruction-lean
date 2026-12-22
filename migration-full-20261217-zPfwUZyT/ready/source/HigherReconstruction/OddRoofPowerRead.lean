import HigherReconstruction.OddRoofPowerSplice
import HigherReconstruction.OddRoofPowerSites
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

/-- No restriction on the labels or on the ground exponents. -/
theorem rhs_insert (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin (2+b) → Key I) :
    RHS hw (average R) o X =
    evaluate R (1+b) (insertQ hw k o b (polarized k X)) := by
  rw [insert_read,rhs_binary hw (average R) o X (by omega)]

def insertAt (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (n b : ℕ) (h : n = 2+b) : Inv k I n →ₗ[k] Arrays P := by
  subst n
  exact (evaluate R (1+b)).comp (insertQ hw k o b)

theorem insertAt_word (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) (b : ℕ) (h : n = 2+b) :
    RHS hw (average R) o X = insertAt hw R o n b h (polarized k X) := by
  subst n
  exact rhs_insert hw R o X

def sourceRead (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  if h : 2 ≤ n then insertAt hw R o n (n-2) (by omega) else 0

theorem rhs (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (X : Fin n → Key I) :
    RHS hw (average R) o X = sourceRead hw R o n (polarized k X) := by
  by_cases h : 2 ≤ n
  · rw [sourceRead,dif_pos h]
    exact insertAt_word hw R o X (n-2) _
  rw [sourceRead,dif_neg h,LinearMap.zero_apply,rhs_small hw (average R) o X (by omega)]

def targetRead (R : Table P) (n : ℕ) (d : ℤ) : Inv k I n →ₗ[k] Arrays P :=
  (dAt P .even d).comp (evaluate R n) +
  (Norm.Q₂ (Norm.cochain P) (Norm.cochain_symmetric P)).comp (pairMap R n)

theorem target_at (R : Table P) (X : Fin n → Key I) :
    LHS (average R) X = targetRead R n (index (List.ofFn X)) (polarized k X) := by
  rw [lhs,targetRead,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply]

/-- Equality of the two invariant tensor evaluations equals the finite test,
including arity 0 and 1. The index is the actual degree of this input. -/
theorem equation_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (X : Fin n → Key I) :
    LHS (average R) X = RHS hw (average R) o X ↔
      targetRead R n (index (List.ofFn X)) (polarized k X) =
      sourceRead hw R o n (polarized k X) := by
  rw [target_at,rhs]

theorem test_iff_invariant (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    Test hw (average R) o ↔ ∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 1 ≤ Weight.wt W (X i)) →
      targetRead R n (index (List.ofFn X)) (polarized k X) =
      sourceRead hw R o n (polarized k X) := by
  simp only [Test,equation_iff]

#print axioms rhs_insert
#print axioms insertAt_word
#print axioms rhs
#print axioms target_at
#print axioms equation_iff
#print axioms test_iff_invariant
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
