import HigherReconstruction.OddRoofSpinRestrict
import HigherReconstruction.OddRoofSpinOrder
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

theorem compress_basis (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin 2 → Key I) (Y : Fin b → Key I) :
    compress hw k o b (basisWord k X ⊗ₜ[k] basisWord k Y) =
    (2:k)⁻¹ • ∑ t ∈ lane I hw (deg (X 0)+deg (X 1)) (Weight.wt W (X 0)+Weight.wt W (X 1)),
      Weight.entry t (pair o k (X 0) (X 1)) • basisWord k (prepend t Y) := by
  rw [compress,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
      binary,LinearMap.smul_apply,extend_word,← TensorProduct.smul_tmul',map_smul,
      pairKeys_eq,TensorProduct.sum_tmul,map_sum]
  apply congrArg ((2:k)⁻¹ • ·)
  apply sum_congr rfl
  intro t _
  rw [← TensorProduct.smul_tmul',map_smul,push_basis]

def contraction (hw : 1 < W) (k : Type) [Field k]
    (o : Weight.Labels I) (j : Fin (1+b)) (X : Fin (2+b) → Key I) : Space k (Key I) (1+b) :=
  let u := blockAt 2 j X 0
  let v := blockAt 2 j X 1
  ∑ t ∈ lane I hw (deg u+deg v) (Weight.wt W u+Weight.wt W v),
    Weight.entry t (pair o k u v) • basisWord k (replaceAt 2 j X t)

/-- Each ordered seam contributes the degree-one prefix sign times half the
shifted Schouten bracket. No sign depending on a later letter survives. -/
theorem atSeam_formula (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (j : Fin (1+b)) (X : Fin (2+b) → Key I) :
    atSeam hw k o j (basisWord k X) =
      (2:k)⁻¹ • Weight.χ k (lead j X) • contraction hw k o j X := by
  rw [atSeam,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    act_word,map_smul,delta_word,map_smul,compress_basis,map_smul,map_smul,
    smul_comm (orientation k X (spin 2 j)) ((2:k)⁻¹)]
  apply congrArg ((2:k)⁻¹ • ·)
  dsimp only [contraction]
  rw [map_sum,smul_sum,smul_sum]
  apply sum_congr rfl
  intro t ht
  have h : deg t = deg (blockAt 2 j X 0)+deg (blockAt 2 j X 1) :=
    ((lane_iff hw).mp ht).1
  rw [map_smul,act_word,smul_comm (Weight.entry t _) (orientation k _ _),
    ← mul_smul,← spin_sign k j X t h]
  rfl

theorem orderedQ_formula (hw : 1 < W) (k : Type) [Field k] [CharZero k]
    (o : Weight.Labels I) (X : Fin (2+b) → Key I) :
    orderedQ hw k o b (basisWord k X) =
      ∑ j : Fin (1+b), (2:k)⁻¹ • Weight.χ k (lead j X) • contraction hw k o j X := by
  rw [orderedQ,LinearMap.sum_apply]
  exact sum_congr rfl (fun j _ => atSeam_formula hw k o j X)

#print axioms compress_basis
#print axioms atSeam_formula
#print axioms orderedQ_formula
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
