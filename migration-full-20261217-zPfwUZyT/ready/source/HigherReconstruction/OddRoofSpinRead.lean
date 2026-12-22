import HigherReconstruction.OddRoofSpinFormula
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

theorem ordered_read (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (z : Inv k I (2+b)) :
    evaluate R (1+b) (insertQ hw k o b z) =
      ((1+b).factorial:k)⁻¹ • rowMap R (1+b) (orderedQ hw k o b z.val) := by
  rw [evaluate_fixed,orderedQ_restrict]

/-- Ordered source operator, using the untouched graph row after the signed sum
of contractions of adjacent letters. -/
def consecutiveAt (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (n b : ℕ) (h : n = 2+b) : Inv k I n →ₗ[k] Arrays P := by
  subst n
  exact ((1+b).factorial:k)⁻¹ •
    (rowMap R (1+b)).comp ((orderedQ hw k o b).comp (Inv k I (2+b)).subtype)

theorem consecutiveAt_eq (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (n b : ℕ) (h : n = 2+b) :
    consecutiveAt hw R o n b h = insertAt hw R o n b h := by
  subst n
  apply LinearMap.ext
  intro z
  exact (ordered_read hw R o z).symm

def consecutive (R : Table P) (o : Weight.Labels I) (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  if h : 2 ≤ n then consecutiveAt (W:=2) (by decide) R o n (n-2) (by omega) else 0

theorem consecutive_eq (R : Table P) (o : Weight.Labels I) (n : ℕ) :
    consecutive R o n = ordinary R o n := by
  simp only [consecutive,consecutiveAt_eq,ordinary,sourceRead]

theorem ordinary_read (R : Table P) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    ordinary R o (2+b) z = ((1+b).factorial:k)⁻¹ •
      rowMap R (1+b) (orderedQ (W:=2) (by decide) k o b z.val) := by
  rw [ordinary,sourceRead,dif_pos (by omega)]
  have e (b' : ℕ) (h : 2+b = 2+b') :
      insertAt (W:=2) (by decide) R o (2+b) b' h z =
        evaluate R (1+b) (insertQ (W:=2) (by decide) k o b z) := by
    obtain rfl : b = b' := by omega
    rfl
  rw [e,ordered_read]

theorem polynomial_consecutive (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    (∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 0 ≤ (X i).r) → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → LHS (average R) X w = RHS hw (average R) o X w) ↔
    (∀ {n : ℕ} (z : Inv k I n), Supported (fun j => 0 ≤ j.r) z → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum R n z w = consecutive R o n z w) := by
  simp only [consecutive_eq]
  exact polynomial_iff hw R o

#print axioms ordered_read
#print axioms consecutiveAt_eq
#print axioms consecutive_eq
#print axioms ordinary_read
#print axioms polynomial_consecutive
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
