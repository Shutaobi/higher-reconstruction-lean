import HigherReconstruction.OddRoofSpinRaw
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

def toPoly (k I : Type) [Field k] : Letters k (Key I) →ₗ[k] LP k I :=
  Finsupp.linearCombination k (fun i => Cut.keyAtom i (1:k))

omit [Fintype I] [DecidableEq I] in
theorem entry_toPoly (x : Letters k (Key I)) (i : Key I) :
    Weight.entry i (toPoly k I x) = x i := by
  rw [toPoly,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,sum_eq_single i]
  · rw [map_smul,Cut.entry_keyAtom,if_pos rfl,smul_eq_mul,mul_one]
  · intro j _ ne
    rw [map_smul,Cut.entry_keyAtom,if_neg (Ne.symm ne),smul_zero]
  intro h
  rw [Finsupp.notMem_support_iff.mp h,zero_smul,map_zero]

theorem toPoly_inj (k I : Type) [Field k] : Function.Injective (toPoly k I) := by
  intro x y h
  apply Finsupp.ext
  intro i
  rw [← entry_toPoly,← entry_toPoly,h]

variable [CharZero k]
def recover (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    Inv k I 2 →ₗ[k] LP k I :=
  (toPoly k I).comp (BarCoderivation.corestrict.comp ((D hw k o).comp
    ((embed k (Key I) 2).comp (Inv k I 2).subtype)))

theorem binary_core (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) :
    BarCoderivation.corestrict.comp ((D hw k o).comp (embed k (Key I) 2)) =
    binary hw k o := by
  apply tensor_ext
  intro X
  rw [LinearMap.comp_apply,LinearMap.comp_apply,embed_word]
  change Characteristic.read (D hw k o) (List.ofFn X) = _
  have hx : List.ofFn X = [X 0,X 1] := by simp [List.ofFn_succ]
  rw [D_read,hx,binaryOnly,binary,LinearMap.smul_apply,extend_word]

theorem recover_word (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (X : Fin 2 → Key I) :
    recover hw k o (polarized k X) = pair o k (X 0) (X 1) := by
  rw [recover,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      Submodule.subtype_apply,← LinearMap.comp_apply (D hw k o),
      ← LinearMap.comp_apply BarCoderivation.corestrict,binary_core]
  exact binary_realizes hw k o X

#print axioms entry_toPoly
#print axioms toPoly_inj
#print axioms binary_core
#print axioms recover_word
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
