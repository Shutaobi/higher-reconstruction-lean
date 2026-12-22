import HigherReconstruction.DiagonalSelectedSplitChange
import HigherReconstruction.DiagonalOrderedSupportedJoin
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

private abbrev chartOrder := fixedLabels D.residual
abbrev ordered (a : Type) [Field a] [CharZero a] : Palette a D.residual :=
  Unsuspend.Scalar.palette (chartOrder D)

/-- The complex call after the full generator descent: use the original
transported primitive zigzag on this pair, without an arbitrary-field
descent round-trip or a new choice of splitting through Equation.Morse. -/
theorem from_ordered_complex (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (chartOrder D) (D.ordered l))
    (P' : Palette h E.residual)
    (exists_model : Existence h D.residual)
    (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h)
    (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.ordered h) (chartOrder D) (width D.residual))
    (r : D.Recovered E) :
    Contact D.h E.h := by
  obtain ⟨rank,parity,sp,d,sq,e,z⟩ := r
  rw [← parity] at z
  have common := ContactDescent.Small.original exists_model along d z
  have red : Reduced D.h E.h D.o.isSome D.reduced E.reduced := ⟨rank,sp,d,sq,e,common⟩
  let P := D.ordered h
  let V := μ.changeScalar scalar
  have law : A5 V (chartOrder D) P := Unsuspend.Scalar.measured_A5_change (chartOrder D) scalar μ cf
  let C := Cubic.selected V (chartOrder D) P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large D.residual) (law.mc (hW D.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route (C.geometry.family P') p₀ p₁ red cmp
  obtain ⟨L,s,_⟩ := by_bare _ _ p₀ p₁ (d.cubic sp) (e.cubic sq) cos q dr (large D.residual)
  exact law.contact P' dr' L (d.cubic sp) (e.cubic sq) (large D.residual) s

#print axioms from_ordered_complex
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
