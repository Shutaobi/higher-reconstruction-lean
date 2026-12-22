import HigherReconstruction.OddRoofSquareInsert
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

def includeWord (k : Type) [Field k] (M : Key I → Prop) (n : ℕ) :
    domain k M n →ₗ[k] Words k (Key I) :=
  (embed k (Key I) n).comp ((Inv k I n).subtype.comp (domain k M n).subtype)

omit [Fintype I] [DecidableEq I] [CharZero k] in
theorem includeWord_injective (k : Type) [Field k] (M : Key I → Prop) (n : ℕ) :
    Function.Injective (includeWord k M n) :=
  (embed_injective k (Key I) n).comp (Subtype.val_injective.comp Subtype.val_injective)

def lowerAt (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (hm : Closed W M)
    (n m b : ℕ) (h : n = 2+b) (e : m = 1+b) :
    domain k M n →ₗ[k] domain k M m := by
  subst n m
  exact ((insertQ hw k o b).comp (domain k M (2+b)).subtype).codRestrict
    (domain k M (1+b)) (fun z => insert_closed hw o hm z.val z.property)

theorem lowerAt_embed (hw : 1 < W) (o : Weight.Labels I) (hm : Closed W M)
    (n m b : ℕ) (h : n = 2+b) (e : m = 1+b) (z : domain k M n) :
    includeWord k M m (lowerAt hw k o hm n m b h e z) = D hw k o (includeWord k M n z) := by
  subst n m
  exact invariant hw o z.val

/-- Zero in lengths zero and one. Otherwise use the actual binary
unshuffle on the specified supported invariant subspace. -/
def lower (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (hm : Closed W M) (n : ℕ) :
    domain k M n →ₗ[k] domain k M (n-1) :=
  if _h : 2 ≤ n then lowerAt hw k o hm n (n-1) (n-2) (by omega) (by omega)
  else 0

theorem lower_embed (hw : 1 < W) (o : Weight.Labels I) (hm : Closed W M)
    (z : domain k M n) :
    includeWord k M (n-1) (lower hw k o hm n z) = D hw k o (includeWord k M n z) := by
  by_cases h : 2 ≤ n
  · rw [lower,dif_pos h]
    exact lowerAt_embed hw o hm _ _ _ _ _ z
  rw [lower,dif_neg h,LinearMap.zero_apply,map_zero]
  exact (short_zero hw k o z.val.val (by omega)).symm

theorem lower_square (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (hm : Closed W M) (n : ℕ) :
    (lower hw k o hm (n-1)).comp (lower hw k o hm n) = 0 := by
  apply LinearMap.ext
  intro z
  apply includeWord_injective k M (n-1-1)
  rw [LinearMap.comp_apply,lower_embed,lower_embed,LinearMap.zero_apply,map_zero]
  exact square hw o z.val

theorem polynomial_square (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (n : ℕ) :
    (lower hw k o (closed_polynomial W) (n-1)).comp
      (lower hw k o (closed_polynomial W) n) = 0 :=
  lower_square hw k o (closed_polynomial W) n

#print axioms includeWord_injective
#print axioms lowerAt_embed
#print axioms lower_embed
#print axioms lower_square
#print axioms polynomial_square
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
