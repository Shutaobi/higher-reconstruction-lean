import HigherReconstruction.JMReads

/-!
# Single selected common program, no endpoint or comparison assertion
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

namespace Equation
variable {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {k' : Type} [Field k'] [CharZero k']
  {K : Type z} [Field K] [LinearOrder K]
  {T : Palette k' (E.split M).normalized.residual} (A : Program K T)
  (U : Palette k' (F.split M).normalized.residual)
local notation "D₀" => A.geometry.family T
local notation "D₁" => A.geometry.family U

open OneWidth
variable (H : E.Selector F M (A.geometry.family T) (A.geometry.family U))
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (ext : DR214 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (dr' : DR22 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (d : (A.series (index (E.split M).normalized.residual) (hw (E.split M).normalized.residual)).DG (index (E.split M).normalized.residual))

include H ch nul cos dr ext dr' d in
theorem program_residual (r : E.ReadPoint F M) : E.ResidualContact F M := by
  let i := (E.split M).normalized.residual
  let Q := A.comparison (index i) (hw i) ext d
  have inj := (A.bijective (index i) (hw i) ext d dr').1
  let τ : E.SingleTrace F M (A.geometry.family T) (A.geometry.family U) := H.once ch nul r
  have b := E.program_boundary F M A U (hw i) ext d (hW i) τ
  exact H.from_one ch nul r cos Q inj (large i) dr b

#print axioms program_residual
end Equation
end HigherReconstruction.ResidueDual.Node.Chart

