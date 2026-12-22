import HigherReconstruction.DiagonalSection31CFActualFixedGridRawBlocksTail31

/-! The same odd defect is evaluated on typed source letters. At a
fixed homogeneous high-order source slot its output has high order in
the literal completed odd tail. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
open HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]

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
variable {P : Palette k I} {W : ℕ}
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical

open Function
open Probe (Fits typed output total_grade)
variable [CharZero k] {R : Table P} (hW : 1 < W)
variable {n : ℕ} {ds : Fin n → ℤ}

def fixedDefect31 (R : Table P) (o : Weight.Labels I) (p : Fin n → ℤ) (x : Fin n → LP k I) : Arrays P :=
  fixedRaw31 hW R o (typed p x)

variable (g : FixedGuard31 W R 0 0)

include g in
theorem fixedDefectFits31 (o : Weight.Labels I) {p : Fin n → ℤ} {x : Fin n → LP k I}
    (h : Fits W p ds x) :
    fixedDefect31 hW R o p x ∈ tail P .fixed W (∑ i, ds i) (output p univ+1) := by
  have e := tail_d P (fixedExtendGuard31 hW g h.full)
  rw [total_grade] at e
  rw [fixedDefect31,fixedRaw31,total_grade]
  refine Submodule.sub_mem _ (Submodule.add_mem _ e (Submodule.smul_mem _ _ ?_)) ?_
  · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (fixedOutBlockTail31 hW g h s)
  · exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (fixedInBlockTail31 hW g o h s)

include g in
theorem fixedDefectFiltered31 (o : Weight.Labels I) (p : Fin n → ℤ) (x : Fin n → LP k I)
    (hx : ∀ j, x j ∈ Weight.Pos k I W (p j)) (i : Fin n) {r : ℤ} {a : LP k I}
    (hr : 1 ≤ r) (ha : a ∈ Weight.space k I W (p i) r) :
    fixedDefect31 hW R o p (update x i a) ∈ tail P .fixed W r (output p univ+1) := by
  let d : Fin n → ℤ := fun j => if j=i then r else 1
  have h : Fits W p d (update x i a) := by
    intro j
    by_cases e : j=i
    · subst j
      rw [update_self]
      simpa only [d,if_true] using And.intro hr ha
    rw [update_of_ne e]
    simp only [d,if_neg e]
    exact ⟨le_rfl,hx j⟩
  apply tail_mono P _ (fixedDefectFits31 hW g o h)
  have hle := single_le_sum (f:=d) (fun j _ => le_trans zero_le_one (h j).1) (mem_univ i)
  simpa only [d,if_true] using hle

#print axioms fixedDefectFits31
#print axioms fixedDefectFiltered31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
