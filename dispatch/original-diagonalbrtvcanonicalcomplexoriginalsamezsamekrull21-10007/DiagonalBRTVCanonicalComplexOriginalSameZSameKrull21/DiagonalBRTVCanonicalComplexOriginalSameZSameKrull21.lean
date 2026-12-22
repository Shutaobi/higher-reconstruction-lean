import HigherReconstruction.DiagonalBRTVCanonicalComplexOriginalRingConsequenceSameZ31
import HigherReconstruction.DiagonalSelectedTwIntrinsic

/-! Use the exact actual supported comparison produced by original
5734 when it is fed to the same-witness 7657 result. The two finite
Krull dimensions are on the unchanged original rings and imply equal
ambient variable counts; equal ambient counts, a domain condition,
or a reselected stabilizing equivalence are not premises. The new
ordinary ring isomorphism is not asserted to be a descent of one
given arbitrary stabilized isomorphism. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar
open Characteristic.K.HExt.Unary.Monomial
open PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table.Walk
open Axis.MatrixBar.FirstJet BRTV BRTV.SYStalk.OmegaCup31
open ContactDescent.Small.Bridge (PublishedSingleArrowHomotopyInverse31 Uniqueness)
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes.Configuration
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth
open DiagonalPowerBoxes
open BRTV.Hyperbolic
attribute [local irreducible] BRTV.Source.presentation

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']
  [IsLocalRing R] [IsLocalRing R']

theorem originalRingConsequence_canonicalConstructedProjective_complex_sameZ_sameKrull21
    (E : Equation ℂ I R) (F : Equation ℂ I' R') (M : Morse ℂ)
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} ℂ,
      LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} ℂ,
      LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} ℂ) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} ℂ)
    (Ka : LiteralKellerOrdinaryAcrossRight31.{0,0,1} ℂ)
    (Kd : LiteralKellerOrdinarySplitGeneration31.{0,0} ℂ)
    (pa : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I) (R:=R)
      (F:=(E.split M).normalized.potential) (BRTV.Source.presentation (E.split M) (E.chart M)))
    (pb : Fibre.ConstructedProjectiveQuartetInputs31 (k:=ℂ) (I:=I') (R:=R')
      (F:=(F.split M).normalized.potential) (BRTV.Source.presentation (F.split M) (F.chart M)))
    (p : OnPerfect (actualSYReferenceSingularity31 ℂ (R:=R)).supported
      (actualSYReferenceSingularity31 ℂ (R:=R')).supported)
    (cf : Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31 (fixedLabels (E.split M).normalized.residual))
    (inverse : PublishedSingleArrowHomotopyInverse31.{0,0} ℂ)
    (cmp : Uniqueness.{0,0} ℂ) (cos : Graph.COS41.{0,0} ℂ)
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ (E.split M).normalized.residual)
    (roots : HHPrimitive.Block.RootCondition ℂ) (d : ℕ)
    (hdL : _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R d)
    (hdR : _root_.HigherReconstruction.PrimeGrowth.Hypersurface.Dimension R' d) :
    Fintype.card I = Fintype.card I' ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[ℂ] R') := by
  have hmin : E.MinimalContact F M :=
    (E.originalRingConsequence_canonicalConstructedProjective_complex_fromPublishedSameZ31
      F M Js Jl Ks Kl Ka Kd pa pb p cf inverse cmp cos dr roots).1
  exact E.equal_dimension F M hdL hdR hmin

#print axioms originalRingConsequence_canonicalConstructedProjective_complex_sameZ_sameKrull21
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
