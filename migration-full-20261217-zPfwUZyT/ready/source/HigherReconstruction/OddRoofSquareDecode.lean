import HigherReconstruction.OddRoofSquareTags
import HigherReconstruction.OddRoofSquareJacobi
import HigherReconstruction.OddRoofSquareThree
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

variable [CharZero k]
theorem decode (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (X : Fin 2 → Key I) (Y : Fin 1 → Key I) :
    recover hw k o (splice hw k o 1 ((polarized k X).val ⊗ₜ[k] (polarized k Y).val)) =
      inner k o (X 0) (X 1) (Y 0) := by
  rw [splice_word,map_sum,inner]
  conv_rhs => rw [exact_expansion hw (pair_slice (W:=W) o k (X 0) (X 1))]
  rw [map_sum,LinearMap.sum_apply]
  apply sum_congr rfl
  intro t ht
  have h₀ : prepend t Y 0 = t := congrFun (prefix_left t Y) 0
  have h₁ : prepend t Y 1 = Y 0 := congrFun (prefix_right t Y) 0
  rw [map_smul,recover_word,h₀,h₁,map_smul,LinearMap.smul_apply,
      ← ((lane_iff hw).mp ht).1]
  rfl

theorem jacobi_at_three (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 3 → Key I) :
    recover hw k o (insertQ hw k o 1 (polarized k X)) = 0 := by
  rw [insertQ,LinearMap.comp_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    deconcatenate,map_sum,map_sum]
  simp only [map_smul,decode]
  rw [sum_three]
  have x₀ : ab.val = 1 := rfl
  have x₁ : ac.val = swap 1 2 := rfl
  rw [phase_bc, x₀, x₁, orient_id,one_smul,phase_swap k X 1 2 rfl]
  simp only [left,right,Function.comp_apply,Equiv.Perm.one_apply]
  change inner k o (X 0) (X 1) (X 2) + _ + _ = 0
  rw [show swap (1:Fin 3) 2 (Fin.castAdd 1 (0:Fin 2)) = 0 by decide,
      show swap (1:Fin 3) 2 (Fin.castAdd 1 (1:Fin 2)) = 2 by decide,
      show swap (1:Fin 3) 2 (Fin.natAdd 2 (0:Fin 1)) = 1 by decide,
      show bc.val (Fin.castAdd 1 (0:Fin 2)) = 1 by decide,
      show bc.val (Fin.castAdd 1 (1:Fin 2)) = 2 by decide,
      show bc.val (Fin.natAdd 2 (0:Fin 1)) = 0 by decide]
  exact triple k o (X 0) (X 1) (X 2)

theorem core_three (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 3 → Key I) :
    BarCoderivation.corestrict
      (D hw k o (D hw k o (embed k (Key I) 3 (polarized k X).val))) = 0 := by
  apply toPoly_inj k I
  rw [map_zero,← invariant hw o (b:=1)]
  exact jacobi_at_three hw k o X

#print axioms decode
#print axioms jacobi_at_three
#print axioms core_three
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
