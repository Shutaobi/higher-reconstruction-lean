import HigherReconstruction.OddRoofSpinSpread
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

def compress (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (b : ℕ) :
    (Space k (Key I) 2 ⊗[k] Space k (Key I) b) →ₗ[k] Space k (Key I) (1+b) :=
  (push k I b).comp (TensorProduct.map (binary hw k o) LinearMap.id)

theorem spread_compress (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 2 → Key I) (Y : Fin b → Key I) :
    spread k I b (compress hw k o b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val)) =
      (splice hw k o b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val)).val := by
  rw [compress,splice,LinearMap.comp_apply,LinearMap.comp_apply,TensorProduct.map_tmul,
    LinearMap.id_apply,spread_eq]

/-- Select the adjacent pair, apply the ordered binary contraction, put its
value in that same position. The two signed moves are independent of the
input coefficients. -/
def atSeam (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (j : Fin (1+b)) :
    Space k (Key I) (2+b) →ₗ[k] Space k (Key I) (1+b) :=
  ((signed k I (1+b)).act (spin 1 j)⁻¹).comp
    ((compress hw k o b).comp
      ((delta k (Key I) 2 b).comp ((signed k I (2+b)).act (spin 2 j))))

def orderedQ (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (b : ℕ) :
    Space k (Key I) (2+b) →ₗ[k] Space k (Key I) (1+b) :=
  ∑ j : Fin (1+b), atSeam hw k o j

theorem orderedQ_fixed (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    orderedQ hw k o b z.val =
      spread k I b (compress hw k o b (delta k (Key I) 2 b z.val)) := by
  rw [orderedQ,LinearMap.sum_apply,spread,LinearMap.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [atSeam,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    (Action.stable_iff _ _).mp z.property (spin 2 j)]

theorem orderedQ_word (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin (2+b) → Key I) :
    orderedQ hw k o b (polarized k X).val =
      (insertQ hw k o b (polarized k X)).val := by
  rw [orderedQ_fixed,insertQ,LinearMap.comp_apply,LinearMap.comp_apply,
    Submodule.subtype_apply,deconcatenate,map_sum,map_sum,map_sum,Submodule.coe_sum]
  apply sum_congr rfl
  intro τ _
  rw [map_smul,map_smul,map_smul,Submodule.coe_smul_of_tower,spread_compress]

/-- Restriction of the ordered sum on all tensors agrees on every true
invariant with the single-cut Q₂ insertion. -/
theorem orderedQ_restrict (hw : 1 < W) (o : Weight.Labels I) (z : Inv k I (2+b)) :
    orderedQ hw k o b z.val = (insertQ hw k o b z).val := by
  let F := (orderedQ hw k o b).comp (Inv k I (2+b)).subtype
  let G := (Inv k I (1+b)).subtype.comp (insertQ hw k o b)
  exact (on_tensors (fun _ => True) F G).mp (fun X _ => orderedQ_word hw k o X)
    z (fun _ _ _ => trivial)

#print axioms spread_compress
#print axioms orderedQ_fixed
#print axioms orderedQ_word
#print axioms orderedQ_restrict
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
