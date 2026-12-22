import HigherReconstruction.DiagonalSection31SelectedPrimitiveRoute31
import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSection31ActualBareOddGeometryPath31
import HigherReconstruction.DiagonalSection31CFActualOddCompletedTaylorContact31

/-! The same recovered primitive pair as the ordinary argument. In the
odd branch the adjusted bar path stays on E₁ through the genuine
filtered CF comparison, then uses the same polynomial contact ODE. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
universe z w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  (D : Data h I J) (E : Data h I' J')
  {K : Type z} [Field K] [LinearOrder K]

theorem from_ordered_complex_literal_odd31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (evenDR : D.o.isSome = false → DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (oddDR : D.o.isSome = true →
      Grid.DR22ActualOddInput31 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (r : D.Recovered E) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  let P := D.ordered h
  let o := fixedLabels D.residual
  let V := μ.changeScalar scalar
  have law : A5 V o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  let C := Cubic.selected V o P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large D.residual) (law.mc (hW D.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route_of_residual_zigzag31
    (C.geometry.family P') p₀ p₁ sp d sq e z crossing cmp
  have hf := d.cubic sp
  have hg := e.cubic sq
  refine ⟨rank,parity,?_⟩
  cases hp : D.o.isSome with
  | false =>
    rw [hp] at q
    have link := bare_even _ _ p₀ p₁ hf hg cos q (large D.residual)
    exact law.contact P' (evenDR hp) _ hf hg (large D.residual) link
  | true =>
    rw [hp] at q
    have realEqOnV : Unsuspend.PropositionA5 V o P := (Unsuspend.dictionary V o P).mpr law
    have j := actualBareOddGeometryPath31 C.geometry P P' p₀ p₁ hf hg cos q
      (large D.residual)
    exact printedCFActualOddContactFromDR22_31 V o P (large D.residual) _
      realEqOnV (oddDR hp) hf hg j

#print axioms from_ordered_complex_literal_odd31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
