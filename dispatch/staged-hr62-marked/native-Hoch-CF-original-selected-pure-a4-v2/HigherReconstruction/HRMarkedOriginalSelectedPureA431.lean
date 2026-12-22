import HigherReconstruction.DiagonalSelectedComplexCall

/-! The actual selected left A4 is obtained from the same A5. Rank
transports its pure identity to the right palette, not its mixed law. -/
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

theorem originalSelectedPureA4_left31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l)) :
    ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).A4 := by
  let P := D.ordered h
  let V := μ.changeScalar scalar
  let o := fixedLabels D.residual
  have law : A5 V o P := Unsuspend.Scalar.measured_A5_change o scalar μ cf
  let C := Cubic.selected V o P
  have p₀ : (C.geometry.family P).A4 :=
    C.program.pure_a4_of_mc (large D.residual) (law.mc (hW D.residual))
  have hg : C.geometry = Stokes.Configuration.family V := Stokes.Configuration.same V o P
  rw [hg] at p₀
  exact p₀

omit [CharZero l] in
theorem originalSelectedPureA4_right31 (μ : Star.Analytic K l) (scalar : l →+* h)
    (P' : Palette h E.residual)
    (rank : Fintype.card D.residual = Fintype.card E.residual)
    (p : ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).A4) :
    ((Stokes.Configuration.family (μ.changeScalar scalar)).family P').A4 :=
  (Stokes.Configuration.family (μ.changeScalar scalar)).polarized_by_rank
    (D.ordered h) P' rank p

#print axioms originalSelectedPureA4_left31
#print axioms originalSelectedPureA4_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
