import HigherReconstruction.PaperJoins.Sec031OriginalRawSplitLiteralPrimitiveWithoutMaximalOmissions
import HigherReconstruction.DiagonalSelectedTwFlowSimple
import HigherReconstruction.DiagonalSection31PublishedRealCFEquation731
import HigherReconstruction.PaperJoins.Sec031ActualNativeDRRecognitionExternalPiZeroOnly
import Mathlib.Data.Complex.Basic

/-! The full standalone printed Proposition 3.1 over C, without the
extra maximal-omitted-variable chart hypothesis used for Proposition 2.5.
The given primitive ends are formed from the original split tensor Koszul
factorizations. We apply the literal primitive-to-residual theorem on
the empty adapted set, so neither the residual equation nor its primitive
end has been transported to a different normalization. Then use the
same actual graph comparison and the native recognized D–R maps. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open PointRecovery.Morita DiagonalMixed
universe w w'
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 190000
set_option maxRecDepth 7500

theorem originalStandaloneProposition31RawSplitViaPhysicalCFNativeDR31
    (A : Split ℂ I J) (B : Split ℂ I' J')
    (zPrim : Zigzag A.originalRawPrimitiveDGEnd31 B.originalRawPrimitiveDGEnd31)
    (hCF : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.residual))
    (ex : Existence ℂ A.residual) (along : Along ℂ A.residual B.residual)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : ActualNativeDRPiZeroInput31 ℂ A.residual) :
    Fintype.card A.residual = Fintype.card B.residual ∧
      A.o.isSome = B.o.isSome ∧ Contact A.h B.h := by
  have sqMinus : ∃ a : ℂ, a*a = -1 := ⟨Complex.I,Complex.I_mul_I⟩
  obtain ⟨rank,parity,z⟩ := A.originalRawPrimitiveRecovers31 B
    (fun _ => sqMinus) (fun _ => sqMinus) zPrim
  let x := A.originalRawReduced31
  let y := B.originalRawReduced31
  have sp : DiagonalMixed.Splits A.h x := A.originalRawReducedSplits31
  have sq : DiagonalMixed.Splits B.h y := B.originalRawReducedSplits31
  have d : HExt.Deep x := A.originalRawReducedDeep31
  have e : HExt.Deep y := B.originalRawReducedDeep31
  change Zigzag (HExt.model x A.o.isSome) (HExt.model y B.o.isSome) at z
  rw [←parity] at z
  have common := ContactDescent.Small.original ex along d z
  have red : Reduced A.h B.h A.o.isSome x y := ⟨rank,sp,d,sq,e,common⟩
  let labels := fixedLabels A.residual
  let Pℝ : Palette ℝ A.residual := Unsuspend.Scalar.palette labels
  let P : Palette ℂ A.residual := Unsuspend.Scalar.palette labels
  let P' : Palette ℂ B.residual := Unsuspend.Scalar.palette (fixedLabels B.residual)
  have hn : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.NormalizedInput Star.actualRealAnalytic31 (fixedLabels A.residual) :=
    _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 (fixedLabels A.residual) hCF
  have realLaw : Unsuspend.PropositionA5 Star.actualRealAnalytic31 labels Pℝ :=
    (_root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.proposition Star.actualRealAnalytic31 labels Pℝ _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.preferred_order).mp hn.2
  let V := Star.actualRealAnalytic31.changeScalar Complex.ofRealHom
  have law : A5 V labels P :=
    Unsuspend.Scalar.measured_A5_change labels Complex.ofRealHom Star.actualRealAnalytic31 realLaw
  let C := Cubic.selected V labels P
  have p₀ : (C.geometry.family P).A4 := C.program.pure_a4_of_mc
    (large A.residual) (law.mc (hW A.residual))
  have p₁ : (C.geometry.family P').A4 := C.geometry.polarized_by_rank P P' rank p₀
  obtain ⟨q⟩ := (C.geometry.family P).selected_route (C.geometry.family P') p₀ p₁ red cmp
  let recognized := actualNativeDRPiZeroConsumes31 dr
  obtain ⟨L,s,_⟩ := by_bare _ _ p₀ p₁ (d.cubic sp) (e.cubic sq) cos q
    (fun _ => recognized.1) (large A.residual)
  exact ⟨rank,parity,law.contact P' (recognized.2 P labels (width A.residual))
    L (d.cubic sp) (e.cubic sq) (large A.residual) s⟩

#print axioms originalStandaloneProposition31RawSplitViaPhysicalCFNativeDR31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
