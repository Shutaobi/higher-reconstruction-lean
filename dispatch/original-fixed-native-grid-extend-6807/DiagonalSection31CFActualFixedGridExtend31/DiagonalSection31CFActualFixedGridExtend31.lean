import HigherReconstruction.DiagonalSection31CFActualFixedGridStep31
/-! This is an estimate for the existing `Grid.eval` and `Grid.extend`,
not the even-valued `Grid.Series` and not a separate odd completion. -/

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
variable {s r q : ℤ} {u : Word k I} {R : Table P} (hW : 1 < W)

theorem fixedEvalGuard31 (m : ℕ) (hu : Bound W r u) (g : FixedGuard31 W R s q) :
    eval hW m R u ∈ tail P .fixed (W:ℤ) (r+s) (out u+q) := by
  induction hu generalizing R s q with
  | empty => exact g [] (by simp [Good])
  | @snoc a b p u x _ _ hx ih =>
    rw [eval_snoc,out_snoc,add_assoc,add_assoc]
    exact ih (fixedStepGuard31 hW m g hx)

theorem fixedExtendGuard31 (g : FixedGuard31 W R 0 0) (hu : Bound W r u) :
    extend hW R u ∈ tail P .fixed (W:ℤ) r (out u) := by
  apply local_tail
  intro w
  refine ⟨eval hW (cutoff I W (out u) w.length) R u, ?_, rfl⟩
  simpa only [add_zero] using fixedEvalGuard31 hW (cutoff I W (out u) w.length) hu g

#print axioms fixedEvalGuard31
#print axioms fixedExtendGuard31

end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
