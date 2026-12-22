import HigherReconstruction.OddRoofCFSevenControl
import HigherReconstruction.DiagonalNormalEulerMonomial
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


namespace Indexed

open CFSource.Control
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.HKR
open Weight.CellLink (key)

def vacant (I : Type) [Fintype I] : Cell I 0 := ⟨0,by simp⟩

omit [DecidableEq I] [CharZero k] in
theorem vacant_key (I : Type) [Fintype I] : key (vacant I) (0,∅) = constant I 0 := by
  have e : Weight.CellLink.idx (vacant I) = 0 := by
    ext i
    rw [Weight.CellLink.idx_apply]
    rfl
  rw [Weight.CellLink.key,e,Weight.CellLink.tag,if_pos (by rfl)]
  simp [vacant,Resolution.Small.Cell.count,constant]

theorem empty_average (P : Palette k I) (w : Fin 0 → E P) :
    CF.average P (vacant I).word (letterTensor (P.basic ∘ w)) = 1 := by
  rw [CF.average,Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0)),
    LinearMap.smul_apply,CF.ordered_apply]
  simp

theorem unit_read (P : Palette k I) (o : Weight.Labels I) (w : Fin 0 → E P) :
    Cut.firstSum P o 0 (Cut.keyAtom (constant I 0) (1:k)) w = Finsupp.single (P.u,0) 1 := by
  rw [← vacant_key,Cut.firstSum_single P o (vacant I) (0,∅) (1:k)
    (by rw [vacant_key]; simp [constant,Weight.deg]),Cut.eulerTerm,empty_average,
    mul_one,vacant_key,Cut.reorderEuler_zero _ _ (by exact notMem_empty _),
    show Weight.χ k 0 = 1 from if_pos rfl,mul_one,one_smul]
  dsimp only [constant]
  rw [Weight.CellLink.vector_unit,show period k 0 = 1 by rfl,one_smul]
  exact (congrArg P.basic.repr (show P.basic (P.u,0) = 1 from P.evenFrame.one).symm).trans
    (P.basic.repr_self _)

#print axioms vacant_key
#print axioms empty_average
#print axioms unit_read
end Indexed
end Slice
end Power
end Sym
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
