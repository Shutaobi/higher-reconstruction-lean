import HigherReconstruction.DiagonalSection31CFActualFixedGridBlockReads31
import HigherReconstruction.DiagonalSection31CFActualOriginalTargetExpr31

/-! The actual same raw mixed target evaluated on positive keys has
exactly the value obtained from the extended odd rule on these atoms.
This is a signed readback, not an extra equation hypothesis. -/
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

open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion
variable [CharZero k] {R : Table P} (hW : 1 < W) (g : FixedGuard31 W R 0 0)

include g in
theorem fixedRawAtomRead31 (o : Weight.Labels I) {n : ℕ} (j : Fin n → Key I)
    (h : ∀ i, 1 ≤ Weight.wt W (j i)) :
    fixedRaw31 hW R o (fun i => atom k (j i)) =
      printedCFOriginalGridLHS31 P true R j - RHS hW R o j := by
  have hj : Good W (List.ofFn j) := by
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact h i
  have hi (s : Finset (Fin n)) :
      fixedIncoming31 hW R o (part (fun i => atom k (j i)) s) (part (fun i => atom k (j i)) sᶜ) =
        inside hW R o (sublist j s) (sublist j sᶜ) := by
    rw [sub_part,sub_part]
    exact fixedInsideRead31 hW g o (sub_good h s) (sub_good h sᶜ)
  have ho (s : Finset (Fin n)) :
      fixedOutgoing31 hW R (part (fun i => atom k (j i)) s) (part (fun i => atom k (j i)) sᶜ) =
        printedCFOriginalGridOutside31 P true R (sublist j s) (sublist j sᶜ) := by
    rw [sub_part,sub_part]
    exact fixedOutsideRead31 hW g (sub_good h s) (sub_good h sᶜ)
  unfold fixedRaw31 printedCFOriginalGridLHS31 RHS
  rw [all_letters,out_letters,fixedRecover31 hW g hj]
  have hD (p : ℤ) : dAt P .fixed p = dAt P .odd p := rfl
  simp only [hi,ho,printedCFOriginalSide31,hD]

#print axioms fixedRawAtomRead31
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
