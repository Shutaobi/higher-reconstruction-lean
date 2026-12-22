import HigherReconstruction.OddRoofSymPositions
import HigherReconstruction.OddRoofSymAverage
/-! Exact signed adjacent symmetry for the averaged, rather than
the initially supplied, labelled table. -/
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

theorem exchange (R : Table P) (l r : List (Key I)) (a b : Key I) :
    average R (l++a::b::r) =
      Weight.χ k ((deg a-1)*(deg b-1)) • average R (l++b::a::r) := by
  obtain ⟨n,X,i,j,h,hi,hj,e,f⟩ := adjacent l r a b
  rw [← e,← f,average_at,average_at,← hi,← hj]
  exact row_swap R X i j h

theorem flip (R : Table P) (W : ℕ) : Flip W (average R) :=
  fun l r i j _ => exchange R l r i j

#print axioms exchange
#print axioms flip
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
