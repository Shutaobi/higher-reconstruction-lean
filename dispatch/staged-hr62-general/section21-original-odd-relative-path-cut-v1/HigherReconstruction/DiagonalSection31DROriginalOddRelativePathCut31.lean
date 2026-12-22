import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGauge31
import HigherReconstruction.ContactBarPower

/-! The actual relative path does not change on a vector when its
valid local bound is enlarged.  The second theorem reads the relative
product on the very same expanded original adjusted gauge. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog
open Finset

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

theorem actualOddRelativePathAt_extend31 (q r : ℕ) (hqr : q ≤ r) (x : W P)
    (hx : ∀ i : ℕ, q < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) x = 0) (t : k) :
    let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
    pathAt N q t x = pathAt N r t x := by
  let N : Module.End k (W P) := (actualOddRelativeGauge31 P f hf).toLinearMap - 1
  have hxN : ∀ i : ℕ, q < i → (N^i) x = 0 := hx
  change pathAt N q t x = pathAt N r t x
  simp only [pathAt,LinearMap.sum_apply,LinearMap.smul_apply]
  apply Finset.sum_subset (range_mono (by omega))
  intro j _ hj
  rw [mem_range] at hj
  rw [hxN j (by omega),smul_zero]

theorem actualOddExpandedRelativeGauge_read31 (x : W P) :
    expand f (actualOddRelativeGauge31 P f hf x) =
      actualOddPeriodFlip31 P (expand f (actualOddPeriodFlip31 P x)) := by
  let g := actualOddExpandedGaugeIso31 P f hf
  let s := actualOddPeriodFlip31 P
  change g (g.symm (s (g (s x)))) = s (g (s x))
  exact g.apply_symm_apply _

#print axioms actualOddRelativePathAt_extend31
#print axioms actualOddExpandedRelativeGauge_read31
end HigherReconstruction.OddRoof.Taylor.Prism
end
