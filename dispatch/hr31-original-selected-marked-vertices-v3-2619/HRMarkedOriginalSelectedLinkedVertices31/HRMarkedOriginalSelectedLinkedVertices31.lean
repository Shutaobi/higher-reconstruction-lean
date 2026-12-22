import HigherReconstruction.HRMarkedOriginalSelectedLeftVertex31
import HigherReconstruction.HRMarkedOriginalSelectedRightVertex31
import HigherReconstruction.HRMarkedOriginalSelectedAngular31

/-! Preserve the same downstairs L and its odd upstairs witness while
reading the joined vertices in the one actual selected CF comparison. -/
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
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 6500

theorem originalSelectedAngularLink_joinedVertices31
    (μ : Star.Analytic K l) (scalar : l →+* h)
    (cf : Unsuspend.PropositionA5 μ (fixedLabels D.residual) (D.ordered l))
    (dr : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual))
    (P' : Palette h E.residual)
    (p : AngularLink ((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h))
      ((Stokes.Configuration.family (μ.changeScalar scalar)).family P')
      D.o.isSome (width D.residual : ℤ) D.h E.h) :
    ∃ L : Unary.Strict (evenWeights h D.residual) (evenWeights h E.residual),
      Joined (D.ordered h) .even (width D.residual : ℤ)
        ((D.selectedOrderedComparison31 μ scalar cf dr).vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source D.h))
        ((D.selectedOrderedComparison31 μ scalar cf dr).vertex (HigherReconstruction.OddRoof.DiscChart.Weight.source (normalized L E.h))) ∧
      (D.o.isSome = true → ∃ U, Signed (D.ordered h) P'
        (((Stokes.Configuration.family (μ.changeScalar scalar)).family (D.ordered h)).actual D.h)
        (((Stokes.Configuration.family (μ.changeScalar scalar)).family P').actual E.h)
        (width D.residual : ℤ) U ∧ downstairs U = L) ∧
      Contact D.h E.h := by
  obtain ⟨L,l,hodd⟩ := p
  have j := l.2.2
  rw [D.originalSelectedCF_rightVertex31 E μ scalar cf dr P' L,
    ← D.originalSelectedCF_leftVertex31 μ scalar cf dr] at j
  have law : A5 (μ.changeScalar scalar) (fixedLabels D.residual) (D.ordered h) :=
    Unsuspend.Scalar.measured_A5_change (fixedLabels D.residual) scalar μ cf
  exact ⟨L,j,hodd,law.contact P' dr L D.order E.order (large D.residual) l⟩

#print axioms originalSelectedAngularLink_joinedVertices31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
