import HigherReconstruction.OddRoofPowerBinary
import HigherReconstruction.OddRoofPowerGraft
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

def splice (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (b : ℕ) :
    (Space k (Key I) 2 ⊗[k] Space k (Key I) b) →ₗ[k] Inv k I (1+b) :=
  (graft k I b).comp (TensorProduct.map (binary hw k o) LinearMap.id)

theorem splice_word (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I)
    (X : Fin 2 → Key I) (Y : Fin b → Key I) :
    splice hw k o b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val) =
    ∑ t ∈ lane I hw (deg (X 0)+deg (X 1)) (Weight.wt W (X 0)+Weight.wt W (X 1)),
      Weight.entry t (pair o k (X 0) (X 1)) • polarized k (prepend t Y) := by
  rw [splice,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    binary_word,pairKeys_eq,TensorProduct.sum_tmul,map_sum]
  apply sum_congr rfl
  intro t _
  rw [← TensorProduct.smul_tmul',map_smul,graft_word]

theorem splice_read (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin 2 → Key I) (Y : Fin b → Key I) :
    evaluate R (1+b) (splice hw k o b ((polarized k X).val ⊗ₜ[k] (polarized k Y).val)) =
      inside hw (average R) o (List.ofFn X) (List.ofFn Y) := by
  have h : List.ofFn X = [X 0,X 1] := by simp [List.ofFn_succ]
  rw [splice_word,map_sum,h,inside,reducePair]
  apply sum_congr rfl
  intro t _
  rw [map_smul,evaluate_word,prefix_list]

/-- Extract a binary pair and graft its output back into the remaining
invariant input. This uses one cut, no sum over all block lengths. -/
def insertQ (hw : 1 < W) (k : Type) [Field k] [CharZero k] (o : Weight.Labels I) (b : ℕ) :
    Inv k I (2+b) →ₗ[k] Inv k I (1+b) :=
  (splice hw k o b).comp ((delta k (Key I) 2 b).comp (Inv k I (2+b)).subtype)

theorem insert_read (hw : 1 < W) (R : Table P) (o : Weight.Labels I)
    (X : Fin (2+b) → Key I) :
    evaluate R (1+b) (insertQ hw k o b (polarized k X)) =
      ∑ s : {s : Finset (Fin (2+b)) // size s = ⟨2,by omega⟩},
        koszul (fun i => atom k (X i)) s.val •
          inside hw (average R) o (sublist X s.val) (sublist X s.valᶜ) := by
  rw [insertQ,LinearMap.comp_apply,LinearMap.comp_apply,Submodule.subtype_apply,
    deconcatenate,map_sum,map_sum,← Equiv.sum_comp (cutsAt 2 b)]
  apply sum_congr rfl
  intro s _
  rw [map_smul,map_smul,splice_read,left_take,right_drop]
  have hs : s.val.card = 2 := congrArg Fin.val s.property
  rw [show (cutsAt 2 b s).val = unshuffle s.val by rfl,unshuffle_sign]
  have hl := take_unshuffle X s.val
  have hr := drop_unshuffle X s.val
  rw [hs] at hl hr
  rw [hl,hr]
  rfl

#print axioms splice_word
#print axioms splice_read
#print axioms insert_read
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
