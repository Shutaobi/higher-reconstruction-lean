import HigherReconstruction.JRSigned
import HigherReconstruction.HHAngularCFPointed

/-!
# Contact from one actual angular recipe; no independent charts or lists of graphs
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe z
variable {k I J : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 290000
set_option maxRecDepth 6500
open ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow
open Motion Motion.Stokes.Configuration

/-- Fix the order on optional variables once. It is independent of the second palette,
of any graph coefficient, and of the selected component. -/
def fixedLabels (I : Type) [Fintype I] : DiscChart.Weight.Labels I :=
  (Fintype.equivFin (Option I)).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩

namespace Equation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {k' : Type} [Field k'] [CharZero k']
  {K : Type z} [Field K] [LinearOrder K]
  (μ : Star.Analytic K k')
def orderA5 := fixedLabels (E.split M).normalized.residual

def paletteA5 (l : Type) [Field l] [CharZero l] :=
  Palette.choose l (E.split M).normalized.residual

open OneWidth Characteristic.Unfold
variable (D : Core (k':=k') k)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (h : A5 μ (E.orderA5 M) (E.paletteA5 M k'))
  (dr' : DR22 (E.paletteA5 M k') (E.orderA5 M) (width (E.split M).normalized.residual))
  (r : E.ReadPoint F M)


include h in
theorem source_A5 : ((Stokes.Configuration.family μ).family (E.paletteA5 M k')).A4 := by
  let i := (E.split M).normalized.residual
  exact (Cubic.selected μ (E.orderA5 M) (E.paletteA5 M k')).program.pure_a4_of_mc (large i) (h.mc (hW i))

include D ch nul r cos dr h dr' in
theorem from_A5 : E.ResidualContact F M := by
  let i := (E.split M).normalized.residual
  let C := Cubic.selected μ (E.orderA5 M) (E.paletteA5 M k')
  have test : Ordinary.Test C := (Ordinary.test_iff C).mpr ((polynomial_iff μ (E.orderA5 M) (E.paletteA5 M k')).mp h)
  let H := E.for_direct F M C (F.paletteA5 M k') test r D
  let x := H.once ch nul r
  have linked := (E.track F M C (F.paletteA5 M k') D ch nul cos dr test r).2.2.2.1
  exact H.descent ch nul r (h.contact (F.paletteA5 M k') dr' x.L x.hf x.hg (large i) linked)

#print axioms fixedLabels
#print axioms orderA5
#print axioms paletteA5
#print axioms source_A5
#print axioms from_A5
end Equation
end HigherReconstruction.ResidueDual.Node.Chart
