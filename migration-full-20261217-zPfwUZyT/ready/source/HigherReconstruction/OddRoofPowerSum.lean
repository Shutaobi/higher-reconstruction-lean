import HigherReconstruction.OddRoofPowerRead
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

/-- Actual extension of the target degree-indexed unary differential on
inhomogeneous invariant tensors, using their registered output degrees. -/
def targetSum (R : Table P) (n : ℕ) : Inv k I n →ₗ[k] Arrays P :=
  (Finsupp.lsum k (dAt P .even)).comp ((tagged R n).comp (Inv k I n).subtype) +
  (Norm.Q₂ (Norm.cochain P) (Norm.cochain_symmetric P)).comp (pairMap R n)

theorem targetSum_at (R : Table P) (X : Fin n → Key I) :
    LHS (average R) X = targetSum R n (polarized k X) := by
  rw [lhs,targetSum,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,Submodule.subtype_apply,tagged_word,Finsupp.lsum_single,
    evaluate_word]

theorem summed_equation (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin n → Key I) :
    LHS (average R) X = RHS hw (average R) o X ↔
      targetSum R n (polarized k X) = sourceRead hw R o n (polarized k X) := by
  rw [targetSum_at,rhs]

#print axioms targetSum_at
#print axioms summed_equation
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
