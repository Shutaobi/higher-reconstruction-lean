import HigherReconstruction.OddRoofPowerCoordinates
import HigherReconstruction.OddRoofNormOrbit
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


def extend (k : Type) [Field k] [Module k V] (f : (Fin n → A) → V) : Space k A n →ₗ[k] V :=
  (Finsupp.linearCombination k f).comp (coordinates k A n).symm.toLinearMap

theorem extend_word (k : Type) [Field k] [Module k V] (f : (Fin n → A) → V)
    (X : Fin n → A) : extend k f (basisWord k X) = f X := by
  rw [extend,LinearMap.comp_apply,LinearEquiv.coe_coe,coordinates_word,
    Finsupp.linearCombination_single,one_smul]

def permute (k I : Type) [Field k] (π : Equiv.Perm (Fin n)) :
    Space k (Key I) n →ₗ[k] Space k (Key I) n :=
  extend k (fun X : Fin n → Key I => orientation k X π • basisWord k (X ∘ π))

omit [Fintype I] [DecidableEq I] in
theorem permute_word (k : Type) [Field k] (π : Equiv.Perm (Fin n)) (X : Fin n → Key I) :
    permute k I π (basisWord k X) = orientation k X π • basisWord k (X ∘ π) :=
  extend_word _ _ _

theorem permute_one (k I : Type) [Field k] (n : ℕ) :
    permute k I (1 : Equiv.Perm (Fin n)) = LinearMap.id := by
  apply tensor_ext
  intro X
  rw [permute_word,orient_id,one_smul,LinearMap.id_apply]
  rfl

theorem permute_comp (k I : Type) [Field k] (π σ : Equiv.Perm (Fin n)) :
    permute k I (π*σ) = (permute k I σ).comp (permute k I π) := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,permute_word,permute_word,map_smul,permute_word,smul_smul,
    orientation_mul]
  rfl

def signed (k I : Type) [Field k] (n : ℕ) :
    RightAction k (Equiv.Perm (Fin n)) (Space k (Key I) n) where
  act π := permute k I π
  one x := LinearMap.congr_fun (permute_one k I n) x
  mul π σ x := LinearMap.congr_fun (permute_comp k I π σ) x

omit [Fintype I] [DecidableEq I] in
theorem act_word (k : Type) [Field k] (X : Fin n → Key I) (π : Equiv.Perm (Fin n)) :
    (signed k I n).act π (basisWord k X) = orientation k X π • basisWord k (X ∘ π) :=
  permute_word k π X

#print axioms extend_word
#print axioms permute_word
#print axioms permute_one
#print axioms permute_comp
#print axioms signed
#print axioms act_word
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
