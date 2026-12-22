import HigherReconstruction.DiagonalAngularCFScalarOrdered
import HigherReconstruction.JZA5
import HigherReconstruction.PeifferSignedAngular
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
open ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow
open Motion Motion.Stokes.Configuration
open OneWidth Characteristic.Unfold
open PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe z
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {k' l : Type} [Field k'] [CharZero k'] [Field l] [CharZero l]
  {K : Type z} [Field K] [LinearOrder K]
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6500

/-- Only basis coordinates change: this is still literally the residual
variable type and order of the very same equation used in R145. -/
abbrev orderedA5 (l : Type) [Field l] [CharZero l] :
    Palette l (E.split M).normalized.residual :=
  Unsuspend.Scalar.palette (E.orderA5 M)

variable (μ : Star.Analytic K l) (scalar : l →+* k')
    (realLaw : Unsuspend.PropositionA5 μ (E.orderA5 M) (E.orderedA5 M l))
    (D : Core (k':=k') k)
    (ch : Moser.AffineZariski.ChevalleyOpen k)
    (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (U : Palette k' (F.split M).normalized.residual)
    (cos : Graph.COS41.{0,0} k')
    (dr : (E.split M).normalized.o.isSome = true →
      DRComponentInput k' (E.split M).normalized.residual)
    (dr' : DR22 (E.orderedA5 M k') (E.orderA5 M) (width (E.split M).normalized.residual))

include realLaw in
theorem ordered_source :
    ((Stokes.Configuration.family (μ.changeScalar scalar)).family (E.orderedA5 M k')).A4 := by
  let i := (E.split M).normalized.residual
  have law : A5 (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k') :=
    Unsuspend.Scalar.measured_A5_change (E.orderA5 M) scalar μ realLaw
  exact (Cubic.selected (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k')).program.pure_a4_of_mc
    (large i) (law.mc (hW i))

include scalar realLaw D ch nul U cos dr dr' in
/-- Use the palette-quantified chart route of R145, not its wrapper
which picked `Palette.choose` before scalar extending the real law. -/
theorem from_ordered_real (r : E.ReadPoint F M) : E.ResidualContact F M := by
  let C := Cubic.selected (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k')
  have law : A5 (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k') :=
    Unsuspend.Scalar.measured_A5_change (E.orderA5 M) scalar μ realLaw
  have test : Ordinary.Test C := (Ordinary.test_iff C).mpr
    ((polynomial_iff (μ.changeScalar scalar) (E.orderA5 M) (E.orderedA5 M k')).mp law)
  exact E.from_direct F M C U D ch nul cos dr test dr' r

variable [IsLocalRing R] [IsLocalRing S]
    {X : Singularity k R} {Y : Singularity k S}
    (sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : k, a*a = -1)
    (V : Singularity.Comparison (E.split M) (E.chart M) X)
    (V' : Singularity.Comparison (F.split M) (F.chart M) Y)
    (H : Hoch.Standard.{0,0} k) (p : OnPerfect X.supported Y.supported)

include scalar realLaw D ch nul U cos dr dr' sq V V' H p in
/-- The marked equation presentations and the unmarked supported route
are exactly the arguments of the checked point recovery. No second
residue generator or change of period basis is introduced. -/
theorem from_signed_ordered_real :
    E.ReadPoint F M ∧ E.ResidualContact F M := by
  have r := E.read_signed F M sq V V' H p
  exact ⟨r,E.from_ordered_real F M μ scalar realLaw D ch nul U cos dr dr' r⟩

#print axioms ordered_source
#print axioms from_ordered_real
#print axioms from_signed_ordered_real
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end
