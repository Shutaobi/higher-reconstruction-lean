import HigherReconstruction.PaperJoins.Sec031LiteralPrimitiveContactOfPhysicalPointedQ
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import HigherReconstruction.PaperJoins.Sec031ActualNativeDRRecognitionExternalPiZeroOnly
import Mathlib.Data.Complex.Basic

/-! The printed proposition 3.1 over C starts with the given literal primitive
ends, not an independently chosen minimal-model equivalence. The physical CF
input is the published real weighted graph equation itself; both D–R comparison
legs come from the SAME actual native simplicial constructions and the named
pi-zero part of D–R theorem 2.2. No arbitrary auxiliary models, masses, common
period, or unspecified vertex action are inputs. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Data
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem originalProposition31ViaPhysicalRealCFAndNativeDR31
    (D : Data ℂ I J) (E : Data ℂ I' J')
    (zPrim : HigherReconstruction.PointRecovery.Morita.Zigzag
      D.literalPrimitiveDGEnd31 E.literalPrimitiveDGEnd31)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels D.residual))
    (ex : Existence ℂ D.residual) (along : Along ℂ D.residual E.residual)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : ActualNativeDRPiZeroInput31 ℂ D.residual) :
    D.Recovered E ∧ Contact D.h E.h := by
  have sq : ∃ a : ℂ, a*a = -1 := ⟨Complex.I,Complex.I_mul_I⟩
  have r : D.Recovered E := D.recovered_from_literal_primitive_ends31 E
    (fun _ => sq) (fun _ => sq) zPrim
  have hn : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.NormalizedInput Star.actualRealAnalytic31 (fixedLabels D.residual) :=
    _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 (fixedLabels D.residual) hCF
  have realLaw : Unsuspend.PropositionA5 Star.actualRealAnalytic31
      (fixedLabels D.residual) (D.ordered ℝ) :=
    (_root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.proposition Star.actualRealAnalytic31 (fixedLabels D.residual)
      (D.ordered ℝ) _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.preferred_order).mp hn.2
  let recognized := actualNativeDRPiZeroConsumes31 dr
  exact ⟨r,D.from_ordered_complex E Star.actualRealAnalytic31 Complex.ofRealHom realLaw
    (E.ordered ℂ) ex along cmp cos (fun _ => recognized.1)
    (recognized.2 (D.ordered ℂ) (fixedLabels D.residual) (width D.residual)) r⟩

#print axioms originalProposition31ViaPhysicalRealCFAndNativeDR31
end HigherReconstruction.Characteristic.K.HExt.Polar.Data
end
