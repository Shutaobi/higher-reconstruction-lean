import HigherReconstruction.OddRoofSymSplit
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


variable {V : Type} [AddCommMonoid V] [Module k V]

omit [Fintype I] [DecidableEq I] in
theorem signed_sum (k : Type) [Field k] [Module k V] (X : Fin n → Key I)
    (f : List (Key I) → List (Key I) → V) :
    (∑ s : Finset (Fin n), koszul (fun i => atom k (X i)) s •
      f (sublist X s) (sublist X sᶜ)) =
    ∑ t : Split n, orientation k X t.val.2 •
      f ((List.ofFn (X ∘ t.val.2)).take t.val.1.val)
        ((List.ofFn (X ∘ t.val.2)).drop t.val.1.val) := by
  refine Fintype.sum_equiv (splitting n) _ _ ?_
  intro s
  change _ = orientation k X (unshuffle s) •
    f ((List.ofFn (X ∘ unshuffle s)).take s.card) ((List.ofFn (X ∘ unshuffle s)).drop s.card)
  rw [unshuffle_sign,take_unshuffle,drop_unshuffle]
  rfl

def orderedFaces (X : Fin n → Key I)
    (f : List (Key I) → List (Key I) → Arrays P) :=
  ∑ t : Split n, orientation k X t.val.2 •
    f ((List.ofFn (X ∘ t.val.2)).take t.val.1.val)
      ((List.ofFn (X ∘ t.val.2)).drop t.val.1.val)

variable [CharZero k]

theorem LHS_ordered (R : Table P) (X : Fin n → Key I) :
    LHS R X = dAt P .even (index (List.ofFn X)) (R (List.ofFn X)) +
      (2:k)⁻¹ • orderedFaces X (outside R) := by
  rw [LHS,signed_sum k X (outside R)]
  rfl

omit [CharZero k] in
theorem RHS_ordered (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) :
    RHS hw R o X = orderedFaces X (inside hw R o) :=
  signed_sum k X (inside hw R o)

#print axioms signed_sum
#print axioms LHS_ordered
#print axioms RHS_ordered
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
