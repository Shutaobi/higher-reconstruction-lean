import HigherReconstruction.DiagonalSelectedComplexCall

/-! Retain the actual signed angular route on the ordered CF program,
rather than dropping to the contact endpoint. Both angular families come
from the same selected source; A4 on either side is not a new premise. -/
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
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem selectedOrderedAngularLink31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (P' : Palette h E.residual)
    (existsModel : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (r : D.Recovered E) :
    AngularLink ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h))
      ((Stokes.Configuration.family (μ.changeScalar scalar)).family P')
      D.o.isSome (width D.residual : ℤ) D.h E.h := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  have common := ContactDescent.Small.original existsModel along d z
  have red : Reduced D.h E.h D.o.isSome D.reduced E.reduced := ⟨rank,sp,d,sq,e,common⟩
  let P := D.ordered h
  let V := μ.changeScalar scalar
  have law : A5 V (fixedLabels D.residual) P :=
    Unsuspend.Scalar.measured_A5_change (fixedLabels D.residual) scalar μ cf
  let C := Cubic.selected V (fixedLabels D.residual) P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large D.residual) (law.mc (hW D.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route (C.geometry.family P') p₀ p₁ red cmp
  exact by_bare _ _ p₀ p₁ (d.cubic sp) (e.cubic sq) cos q dr (large D.residual)

#print axioms selectedOrderedAngularLink31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
