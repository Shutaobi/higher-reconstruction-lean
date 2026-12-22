import HigherReconstruction.DiagonalBRTVActualSYCanonicalComplexContact31
import HigherReconstruction.DiagonalSelectedTwOriginal

/-! The original Equation interface of the complex canonical supported
reconstruction. The two model comparisons are on the same Morse charts
of these equations, and the profile is the frozen one from Theorem 2.1.
No new choice of a primitive summand, support model, or root is needed. -/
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
attribute [local irreducible] BRTV.Source.presentation

variable {I I' R R' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [CommRing R] [CommRing R'] [_root_.Algebra ℂ R] [_root_.Algebra ℂ R']
  [IsLocalRing R] [IsLocalRing R']

theorem originalProfile_canonicalConstructedProjective_complex_fromPublished31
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
    (dr : Stage.Shift.DR.Simplicial.Equivalences ℂ (E.split M).normalized.residual) :
    E.OriginalProfile F M := by
  have h := Split.contact_canonicalConstructedProjective_complex_fromPublished31
    (E.split M) (F.split M) (E.chart M) (F.chart M) Js Jl Ks Kl Ka Kd
    (E.split_nz M) (F.split_nz M) pa pb p cf inverse cmp cos dr
  have c : E.ResidualContact F M := h.2.2
  have o : (E.split M).o.isSome = (F.split M).o.isSome := h.2.1
  exact ⟨c, ((E.split M).parity_iff (F.split M)).mpr o⟩

#print axioms originalProfile_canonicalConstructedProjective_complex_fromPublished31
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
