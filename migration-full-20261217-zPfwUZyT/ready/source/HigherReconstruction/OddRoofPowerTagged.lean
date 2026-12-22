import HigherReconstruction.OddRoofPowerDelta
import HigherReconstruction.OddRoofNormCF
import Mathlib.LinearAlgebra.DirectSum.Finsupp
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

/-- Add the output degree to the linear operator, using only its actual input
index. Invariant tensors are **sums**, hence the single inverse factorial. -/
def tagged (R : Table P) (n : ℕ) : Space k (Key I) n →ₗ[k] (ℤ →₀ Arrays P) :=
  (n.factorial:k)⁻¹ • extend k (fun X : Fin n → Key I =>
     Finsupp.single (index (List.ofFn X)) (R (List.ofFn X)))

omit [Fintype I] [DecidableEq I] in
theorem perm_index (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :
    index (List.ofFn (X ∘ π)) = index (List.ofFn X) := by
  rw [index,index,((π.ofFn_comp_perm X).map (fun j => deg j-1)).sum_eq]

theorem tagged_word [CharZero k] (R : Table P) (X : Fin n → Key I) :
    tagged R n (polarized k X).val =
      Finsupp.single (index (List.ofFn X)) (average R (List.ofFn X)) := by
  change _ = (Finsupp.lsingle (index (List.ofFn X)) : Arrays P →ₗ[k] ℤ →₀ Arrays P)
    (average R (List.ofFn X))
  rw [tagged,LinearMap.smul_apply,polarized_sum,map_sum,average_at,map_smul,map_sum]
  apply congrArg ((n.factorial:k)⁻¹ • ·)
  apply sum_congr rfl
  intro π _
  rw [map_smul,map_smul,extend_word,perm_index]
  rfl

/-- Two actual polarized Taylor coefficients, separately graded. -/
def piece (R : Table P) (a b : ℕ) :
    (Space k (Key I) a ⊗[k] Space k (Key I) b) →ₗ[k] Norm.Two k (Arrays P) :=
  (finsuppTensorFinsupp k k (Arrays P) (Arrays P) ℤ ℤ).toLinearMap.comp
    (TensorProduct.map (tagged R a) (tagged R b))

theorem piece_word [CharZero k] (R : Table P)
    (X : Fin a → Key I) (Y : Fin b → Key I) :
    piece R a b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val) =
    Norm.pure k (index (List.ofFn X)) (index (List.ofFn Y))
      (average R (List.ofFn X)) (average R (List.ofFn Y)) := by
  rw [piece,LinearMap.comp_apply,TensorProduct.map_tmul,tagged_word,tagged_word,
      LinearEquiv.coe_coe,finsuppTensorFinsupp_single]
  rfl

#print axioms perm_index
#print axioms tagged_word
#print axioms piece_word
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
