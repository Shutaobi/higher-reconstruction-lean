import HigherReconstruction.DiagonalSection31DROriginalOddRelativePathCut31
import HigherReconstruction.DiagonalSection31DROriginalOddRelativeGaugeNilpotence31
import HigherReconstruction.ContactBarLogAssemble

/-! Assemble the existing local finite operators on the same odd bar
word space. Every linearity proof uses a common cut only for its
finitely many inputs. The half correction keeps the literal original
expanded gauge as its forward factor. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.ContactFormal.BarLog

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
variable (P : Palette k I) (f : Arrays P) (hf : GaugeData P f)

def actualOddRelativePathBound31 (x : W P) : ℕ :=
  localBound ((actualOddRelativeGauge31 P f hf).toLinearMap - 1)
    (actualOddRelativeGaugeDeviationNilpotent31 P f hf) x

theorem actualOddRelativePathBound_spec31 (x : W P) :
    ∀ i : ℕ, actualOddRelativePathBound31 P f hf x < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) x = 0 :=
  localBound_spec _ (actualOddRelativeGaugeDeviationNilpotent31 P f hf) x

private def actualOddRelativePathFun31 (t : k) (x : W P) : W P :=
  pathAt ((actualOddRelativeGauge31 P f hf).toLinearMap - 1)
    (actualOddRelativePathBound31 P f hf x) t x

private theorem actualOddRelativePathFun_eq31 (t : k) (x : W P) (r : ℕ)
    (hr : actualOddRelativePathBound31 P f hf x ≤ r) :
    actualOddRelativePathFun31 P f hf t x =
      pathAt ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) r t x :=
  actualOddRelativePathAt_extend31 P f hf (actualOddRelativePathBound31 P f hf x) r hr x
    (actualOddRelativePathBound_spec31 P f hf x) t

def actualOddRelativeBarPath31 (t : k) : Module.End k (W P) where
  toFun := actualOddRelativePathFun31 P f hf t
  map_add' x y := by
    let r := max (actualOddRelativePathBound31 P f hf (x+y))
      (max (actualOddRelativePathBound31 P f hf x) (actualOddRelativePathBound31 P f hf y))
    rw [actualOddRelativePathFun_eq31 P f hf t (x+y) r (le_max_left _ _),
      actualOddRelativePathFun_eq31 P f hf t x r ((le_max_left _ _).trans (le_max_right _ _)),
      actualOddRelativePathFun_eq31 P f hf t y r ((le_max_right _ _).trans (le_max_right _ _)),
      map_add]
  map_smul' a x := by
    let r := max (actualOddRelativePathBound31 P f hf (a • x))
      (actualOddRelativePathBound31 P f hf x)
    change actualOddRelativePathFun31 P f hf t (a • x) = a • actualOddRelativePathFun31 P f hf t x
    rw [actualOddRelativePathFun_eq31 P f hf t (a • x) r (le_max_left _ _),
      actualOddRelativePathFun_eq31 P f hf t x r (le_max_right _ _),map_smul]

theorem actualOddRelativeBarPath_at_cut31 (t : k) (x : W P) (r : ℕ)
    (hr : actualOddRelativePathBound31 P f hf x ≤ r) :
    actualOddRelativeBarPath31 P f hf t x =
      pathAt ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) r t x :=
  actualOddRelativePathFun_eq31 P f hf t x r hr

theorem actualOddRelativeBarPath_at_valid_cut31 (t : k) (x : W P) (q : ℕ)
    (hx : ∀ i : ℕ, q < i →
      (((actualOddRelativeGauge31 P f hf).toLinearMap - 1)^i) x = 0) :
    actualOddRelativeBarPath31 P f hf t x =
      pathAt ((actualOddRelativeGauge31 P f hf).toLinearMap - 1) q t x := by
  let r := max q (actualOddRelativePathBound31 P f hf x)
  exact (actualOddRelativeBarPath_at_cut31 P f hf t x r (le_max_right _ _)).trans
    (actualOddRelativePathAt_extend31 P f hf q r (le_max_left _ _) x hx t).symm

def actualOddCorrectedGauge31 : Module.End k (W P) :=
  (expand f).comp (actualOddRelativeBarPath31 P f hf (2:k)⁻¹)

theorem actualOddCorrectedGauge_at_cut31 (x : W P) (r : ℕ)
    (hr : actualOddRelativePathBound31 P f hf x ≤ r) :
    actualOddCorrectedGauge31 P f hf x =
      ((expand f).comp (pathAt ((actualOddRelativeGauge31 P f hf).toLinearMap - 1)
        r (2:k)⁻¹)) x :=
  congrArg (expand f) (actualOddRelativeBarPath_at_cut31 P f hf (2:k)⁻¹ x r hr)

#print axioms actualOddRelativeBarPath31
#print axioms actualOddRelativeBarPath_at_valid_cut31
#print axioms actualOddCorrectedGauge_at_cut31
end HigherReconstruction.OddRoof.Taylor.Prism
end
