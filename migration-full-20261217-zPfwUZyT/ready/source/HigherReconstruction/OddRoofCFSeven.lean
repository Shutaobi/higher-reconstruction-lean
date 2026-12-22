import HigherReconstruction.OddRoofPowerOrdinary
/-! CF A.8 in invariant tensors vs ordered shuffle coordinates.
The first entry R [] is retained, in particular it can be the nonzero
product. There is no separate Hochschild differential in this version.
The input is a sum, not an average, of signed pure tensors. -/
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


namespace Indexed

def binaryOutput (R : Table P) (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  (Norm.Q₂ (Norm.cochain P) (Norm.cochain_symmetric P)).comp (pairMap R n)

theorem output_at (R : Table P) (X : Fin n → Key I) :
    binaryOutput R n (polarized k X) =
      (2:k)⁻¹ • orderedFaces X (outside (average R)) := by
  rw [binaryOutput,LinearMap.comp_apply,pairMap_at,Norm.evaluate_rows,
    signed_sum k X (outside (average R))]
  rfl

theorem input_at (hw : 1 < W) (R : Table P) (o : Weight.Labels I) (X : Fin n → Key I) :
    ordinary R o n (polarized k X) = orderedFaces X (inside hw (average R) o) := by
  rw [← ordinary_at hw,RHS_ordered]

/-- The exact positive-arity assertion on the first two tensor projections.
The Taylor maps used in pairMap and ordinary are normalized on invariants
as in evaluate_fixed; the binary map acts on a true invariant sum. -/
def Seven (R : Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ z : Inv k I n, Supported (fun j => 0 ≤ j.r) z →
    ∀ w : List (E P), (∀ x ∈ w, 0 ≤ x.2) →
    binaryOutput R n z w = ordinary R o n z w

/-- Ordered shuffles count both orders of the same pair. The factor
one half is not part of any individual bilateral Q₂. -/
def Eight (hw : 1 < W) (R : Table P) (o : Weight.Labels I) : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ X : Fin n → Key I, (∀ i, 0 ≤ (X i).r) →
    ∀ w : List (E P), (∀ x ∈ w, 0 ≤ x.2) →
    ((2:k)⁻¹ • orderedFaces X (outside (average R))) w =
      orderedFaces X (inside hw (average R) o) w

theorem seven_iff (hw : 1 < W) (R : Table P) (o : Weight.Labels I) :
    Seven R o ↔ Eight hw R o := by
  constructor
  · intro h n hn X hx w hw'
    rw [← output_at,← input_at]
    exact h hn _ (polarized_supported k _ X hx) w hw'
  intro h n hn z hz w hw'
  let ρ := (LinearMap.proj w : Arrays P →ₗ[k] Letters k (E P))
  refine (on_tensors (fun j => 0 ≤ j.r) (ρ.comp (binaryOutput R n))
    (ρ.comp (ordinary R o n))).mp ?_ z hz
  intro X hx
  change binaryOutput R n (polarized k X) w = ordinary R o n (polarized k X) w
  rw [output_at,input_at hw]
  exact h hn X hx w hw'

#print axioms output_at
#print axioms input_at
#print axioms seven_iff
end Indexed
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
