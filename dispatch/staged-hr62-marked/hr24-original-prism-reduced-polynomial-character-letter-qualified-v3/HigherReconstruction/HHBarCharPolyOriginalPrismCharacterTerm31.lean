import HigherReconstruction.HHBarCharCellPoint
import HigherReconstruction.HHBarCharSplicePolyZ

/-! The original arity-zero character representative, not just its
cohomology class, is a term of the original reduced polynomial Hom.
Its input is the same frozen relative cocycle z throughout. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open BarTriangular BarCoderivation BarDesuspension HHBarMap
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}

theorem originalPrismReducedCharacterFiber_raw31 (M : Omission T b)
    (ad : Adapted T b) (p : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p) (a : k) :
    (reducedCycle M ad a ((source ad).bar.empty p (fiber z true a))).val.val =
      decode k T (DiagonalBar.symbol (fiber z true a) (1 : DiagonalBar.V k (Index k T))) := by
  let c := fiber z true a
  let q := (source ad).bar.empty p c
  have hEmpty : q.val = BarTriangular.letter (DiagonalBar.symbol c (1 : DiagonalBar.V k (Index k T))) :=
    ((c.property.1).empty).symm
  change MatrixBar.realize k T q.val = _
  have h := congrArg (MatrixBar.realize k T) hEmpty
  exact h.trans (MatrixBar.realize_letter (DiagonalBar.symbol c (1 : DiagonalBar.V k (Index k T))))

/-- Assemble the same primitive unit read into the polynomial reduced
carrier. Polynomiality uses the symbol at the empty word, not coeval. -/
def originalPrismReducedPolyCharacterTerm31 (M : Omission T b)
    (ad : Adapted T b) (p : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p) :
    (M.reducedP true true).X (p + 1) := by
  let F := restrictZ z true
  let w : DiagonalBar.V k (Index k T) := 1
  let s : k → ordinary k I := fun a =>
    (reducedCycle M ad a ((source ad).bar.empty p (fiber z true a))).val.val
  have hPoly := DiagonalBar.Splice.poly_map (decode k T) (DiagonalBar.Splice.poly_symbol F w)
  have hVal (a : k) : decode k T (DiagonalBar.symbol (F.specialize a) w) = s a := by
    have hEq := congrArg (fun c : (source ad).bar.cycles p =>
        decode k T (DiagonalBar.symbol c w))
      (restrictZ_specialize z true a)
    exact hEq.trans (originalPrismReducedCharacterFiber_raw31 M ad p z a).symm
  have hS : Polys.Poly s := (congrArg (fun f : k → ordinary k I => Polys.Poly f) (funext hVal)).mp hPoly
  exact ⟨s, ⟨hS, fun a =>
    (reducedCycle M ad a ((source ad).bar.empty p (fiber z true a))).val.property⟩⟩

theorem originalPrismReducedPolyCharacterTerm_eval31 (M : Omission T b)
    (ad : Adapted T b) (p : ℤ) {W : DiagonalBar.Prism.Odd (source ad)} (z : Relative W p) (a : k) :
    (originalPrismReducedPolyCharacterTerm31 M ad p z).val a =
      (reducedCycle M ad a ((source ad).bar.empty p (fiber z true a))).val.val := rfl

#print axioms originalPrismReducedCharacterFiber_raw31
#print axioms originalPrismReducedPolyCharacterTerm31
#print axioms originalPrismReducedPolyCharacterTerm_eval31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
