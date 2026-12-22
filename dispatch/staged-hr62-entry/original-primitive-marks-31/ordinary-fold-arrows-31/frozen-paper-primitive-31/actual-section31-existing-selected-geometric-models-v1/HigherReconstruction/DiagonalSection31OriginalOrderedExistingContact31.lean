import HigherReconstruction.DiagonalSection31SelectedPrimitiveRoute31
import HigherReconstruction.DiagonalSelectedComplexCall

/-! Proposition 3.1 on the original-field, exact recovered primitive
end pair. The selected source goes through the retained residual
zigzag, without constructing any auxiliary minimal model. The CF,
same-arrow inverse, uniqueness, strictification and DR inputs are
unchanged. The rank and parity are those of the same recovered pair. -/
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

theorem from_ordered_complex_existing_models31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (crossing : Crossing.{0,0} h) (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (r : D.Recovered E) :
    Fintype.card D.residual = Fintype.card E.residual ∧
      D.o.isSome = E.o.isSome ∧ Contact D.h E.h := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  let P := D.ordered h
  let V := μ.changeScalar scalar
  have law : A5 V (fixedLabels D.residual) P :=
    Unsuspend.Scalar.measured_A5_change (fixedLabels D.residual) scalar μ cf
  let C := Cubic.selected V (fixedLabels D.residual) P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large D.residual) (law.mc (hW D.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route_of_residual_zigzag31
    (C.geometry.family P') p₀ p₁ sp d sq e z crossing cmp
  obtain ⟨L,s,_⟩ := by_bare _ _ p₀ p₁ (d.cubic sp) (e.cubic sq) cos q dr (large D.residual)
  exact ⟨rank,parity,law.contact P' dr' L (d.cubic sp) (e.cubic sq) (large D.residual) s⟩

#print axioms from_ordered_complex_existing_models31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
