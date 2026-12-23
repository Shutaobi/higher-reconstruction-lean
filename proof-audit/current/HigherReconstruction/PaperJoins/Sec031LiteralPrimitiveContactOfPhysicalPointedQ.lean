import HigherReconstruction.DiagonalSelectedComplexCall
import HigherReconstruction.DiagonalSection31RecoveredFromLiteralPrimitive31
import HigherReconstruction.PaperJoins.Sec031CFActualGlobalChartFromFinitePhysicalRelations
import HigherReconstruction.PaperJoins.Sec031PointedCFQMorphismChosenPaletteA5

/-! The original, unital dg primitive-end zigzag and the literal weighted CF(9)
map are independent inputs on the *same* residual index. The chart is built
from the stated finite moments: no independent PropositionA5, selected-width
DG certificate, gauge path, or second palette is requested. In the physical
application l = ℝ, τ = 2π and scalar : ℝ →+* ℂ; this is not an embedding
claim about an arbitrary characteristic-zero field. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix
  (CF9CofreeCoordinates31)
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth

universe w w'
variable {h l : Type} [Field h] [CharZero h] [Field l] [CharZero l] [LinearOrder l]
  {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
  {S T : Type} [AddCommGroup S] [Module l S] [AddCommGroup T] [Module l T]

set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem literal_primitive_contact_of_physical_pointed_Q31
    (D : Data h I J) (E : Data h I' J')
    (zPrim : HigherReconstruction.PointRecovery.Morita.Zigzag
      D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31)
    (sqrtOdd : (D.o.isSome = true ∨ E.o.isSome = true) → ∃ a : h, a*a = -1)
    (scalar : l →+* h) (pos : (0:l) < 1) (τ : l) (hτ : τ ≠ 0)
    (mass : (b m : ℕ) → Top b m → l)
    (moments : ∀ b m c, NativeMomentSingleDonor31.rows l b m c = 0 →
      NativeMomentSingleDonor31.masses τ (mass b m) c = 0)
    (F : CF9CofreeCoordinates31 l D.residual S T (fixedLabels D.residual) (D.ordered l))
    (linear9 : F.LiteralCorestriction31 mass)
    (hCF : F.QD.comp F.U = F.U.comp F.QT)
    (ex : Existence h D.residual) (along : Along h D.residual E.residual)
    (cmp : Uniqueness.{0,0} h) (cos : Graph.COS41.{0,0} h)
    (dr : D.o.isSome = true → DRComponentInput h D.residual)
    (dr' : DR22 (D.ordered h) (fixedLabels D.residual) (width D.residual)) :
    D.Recovered E ∧ Contact D.h E.h := by
  obtain ⟨μ, _, _, _, hm⟩ :=
    NativeMomentSingleDonor31.actual_global_chart31 pos τ hτ mass moments
  have r : D.Recovered E := D.recovered_from_literal_primitive_ends31 E
    (fun d => sqrtOdd (Or.inl d)) (fun e => sqrtOdd (Or.inr e)) zPrim
  refine ⟨r, D.from_ordered_complex E μ scalar ?_ (E.ordered h) ex along cmp cos dr dr' r⟩
  apply (Unsuspend.dictionary μ (fixedLabels D.residual) (D.ordered l)).mpr
  exact F.actualA5_of_pointed_Q31 μ mass hm linear9 hCF

#print axioms literal_primitive_contact_of_physical_pointed_Q31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
