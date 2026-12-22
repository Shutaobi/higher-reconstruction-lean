import HigherReconstruction.DiagonalSelectedComplexCall

/-! Build the literal angular Cross from the recovered primitive HExt
zigzag, with the same left and right pure A4 data. -/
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

omit [CharZero l] in
theorem originalSelectedPrimitiveCross31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (P' : Palette h E.residual)
    (existsModel : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (p₀ : ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).A4)
    (p₁ : ((Stokes.Configuration.family (μ.changeScalar scalar)).family P').A4)
    (r : D.Recovered E) :
    Nonempty (((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).Cross
      ((Stokes.Configuration.family (μ.changeScalar scalar)).family P') D.h E.h D.o.isSome) := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  have common := ContactDescent.Small.original existsModel along d z
  have red : Reduced D.h E.h D.o.isSome D.reduced E.reduced := ⟨rank,sp,d,sq,e,common⟩
  exact ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).selected_route
    ((Stokes.Configuration.family (μ.changeScalar scalar)).family P') p₀ p₁ red cmp

#print axioms originalSelectedPrimitiveCross31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
