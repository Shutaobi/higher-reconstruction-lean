import HigherReconstruction.OddRoofSquareLower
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


variable [CharZero k] {M : Key I → Prop}

/-- Apply the unchanged normalized graph Taylor coefficient to a tensor
in the supported invariant subspace. -/
def readOn (R : Table P) (M : Key I → Prop) (n : ℕ) :=
  ((n.factorial:k)⁻¹ • readRows R).comp (includeWord k M n)

theorem read_lower (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (hm : Closed W M) (z : domain k M n) :
    readOn R M (n-1) (lower hw k o hm n z) = afterD hw R o n z.val := by
  rw [readOn,LinearMap.comp_apply,lower_embed]
  rfl

/-- The exact polynomial test on the supported source complex, with
no positivity restriction on the polynomial exponents besides nonnegativity. -/
theorem chain_test (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    (∀ {n : ℕ} (X : Fin n → Key I), (∀ i, 0 ≤ (X i).r) → ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → LHS (average R) X w = RHS hw (average R) o X w) ↔
    (∀ {n : ℕ} (z : domain k (fun j : Key I => 0 ≤ j.r) n), ∀ w : List (E P),
      (∀ x ∈ w, 0 ≤ x.2) → targetSum R n z.val w =
        readOn R _ (n-1) (lower hw k o (closed_polynomial W) n z) w) := by
  rw [polynomial_bar]
  constructor
  · intro h n z w hw'
    rw [read_lower]
    exact h z.val z.property w hw'
  intro h n z hz w hw'
  have e := h (n:=n) ⟨z,hz⟩ w hw'
  rw [read_lower] at e
  exact e

#print axioms read_lower
#print axioms chain_test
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
