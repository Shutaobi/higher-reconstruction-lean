import HigherReconstruction.DiagonalBRTVGivenPerfSelectedProbeSameZRecovered21
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.DiagonalSection31ComplexPrimitiveEndsPublishedInputs31

/-! The original complex contact continuation, with the very same
Recovered supplied by the retained-W/V/z primitive proof. Neither the
old independent recovery terminal nor another witness is called here.
All named real CF, comparison and DR inputs are unchanged. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open Characteristic.K Characteristic.K.HExt.Unary.Monomial
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
open ContactDescent.Small.Bridge (PublishedSingleArrowHomotopyInverse31 Uniqueness
  crossing_from_published_same_arrow_inverse31)
open Axis.MatrixBar.FirstJet BRTV BRTV.SYStalk.OmegaCup31
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open DiagonalPowerBoxes

universe v w
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {J : Type v} {J' : Type w} [Fintype J] [Fintype J']
  (A : Split ℂ I J) (B : Split ℂ I' J')
  {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [_root_.Algebra ℂ R₀] [_root_.Algebra ℂ R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  (e : R₀ ≃ₐ[ℂ] Hyp A.potential) (e' : R₁ ≃ₐ[ℂ] Hyp B.potential)
attribute [local irreducible] BRTV.Source.presentation

theorem contact_canonicalConstructedProjective_complex_fromPublishedSameZ31
    (Js : ∀ C : Category.{0,0,0} ℂ, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : Category.{0,0,1} ℂ, LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} ℂ) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} ℂ)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} ℂ)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} ℂ)
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (pa : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I) (R:=R₀)
      (F:=A.normalized.potential) (BRTV.Source.presentation A e))
    (pb : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I') (R:=R₁)
      (F:=B.normalized.potential) (BRTV.Source.presentation B e'))
    (p : OnPerfect (actualSYReferenceSingularity31 ℂ (R:=R₀)).supported
      (actualSYReferenceSingularity31 ℂ (R:=R₁)).supported)
    (cf : Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels A.normalized.residual))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} ℂ)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ A.normalized.residual) :
    Fintype.card A.normalized.residual = Fintype.card B.normalized.residual ∧
      A.normalized.o.isSome = B.normalized.o.isSome ∧ Contact A.normalized.h B.normalized.h := by
  let U₀ : Hoch.Uniform.{0,0} ℂ :=
    (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl Ka Kd).uniform
  obtain ⟨_,_,_,_,_,_,_,_,same⟩ :=
    actualCanonicalGivenPerf_chosenTwistSameZSelectedProbeRecovered21
      A B e e' nz nz' pa pb p U₀
      (fun _ => Data.section31ComplexNegativeOneRoot31)
      (fun _ => Data.section31ComplexNegativeOneRoot31)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,r⟩ := same
  let M := Star.actualRealAnalytic31
  have hM : Cross.Matrix.Intrinsic.NormalizedInput M (fixedLabels A.normalized.residual) :=
    Cross.Matrix.Intrinsic.actualRealNormalizedInput_of_publishedEquation7_31 _ cf
  have law : Unsuspend.PropositionA5 M (fixedLabels A.normalized.residual)
      (A.normalized.ordered ℝ) :=
    A.normalized.originalSection31A5OfRealNormalizedInput31 M hM
  exact A.normalized.from_ordered_complex_via_single_dr31 B.normalized M Complex.ofRealHom law
    (B.normalized.ordered ℂ) (crossing_from_published_same_arrow_inverse31 inverse) cmp cos dr r

#print axioms contact_canonicalConstructedProjective_complex_fromPublishedSameZ31
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
