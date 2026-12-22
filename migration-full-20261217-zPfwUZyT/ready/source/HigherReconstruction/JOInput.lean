import HigherReconstruction.JMPhysical
import HigherReconstruction.JOTransport
import HigherReconstruction.PeifferPureCFProgram

/-!
# One mixed comparison provides both polarized coefficient laws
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

/-- The general comparison and scalar-extension statements; no graph
or A4 identity is included. -/
structure Core {k' : Type} [Field k'] [CharZero k'] (k : Type) [Field k] [CharZero k] where
  change : Universal k k'
  ex : Kadeishvili.{0,0} k
  crossing : Crossing.{0,0} k
  unique : Uniqueness.{0,0} k'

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
variable (D : Core (k':=k') k)
  (ch : Moser.AffineZariski.ChevalleyOpen k)
  (nul : Moser.InverseLimit.AffineNullstellensatz k)
  (cos : Graph.COS41.{0,0} k')
  (dr : (E.split M).normalized.o.isSome = true →
    DRComponentInput k' (E.split M).normalized.residual)
  (ext : DR214 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (dr' : DR22 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
  (d : (A.series (index (E.split M).normalized.residual) (hw (E.split M).normalized.residual)).DG (index (E.split M).normalized.residual))


/-- Recover a provisional strict coordinate change from the actual
residual dimensions. Its only use is giving the missing second law
needed to select q, *not* specifying q's linear term. -/
def selector (r : E.ReadPoint F M)
    (e : DR214 T (index (E.split M).normalized.residual) (width (E.split M).normalized.residual))
    (dg : (A.series (index (E.split M).normalized.residual) (hw (E.split M).normalized.residual)).DG
      (index (E.split M).normalized.residual))
    (C : Core (k':=k') k) : E.Selector F M D₀ D₁ := by
  let i := (E.split M).normalized.residual
  have s := A.pure_a4 (index i) (hw i) e dg (large i)
  exact ⟨C.change,C.ex,C.crossing,C.unique,s,A.geometry.polarized_by_rank T U r.1 s⟩

#print axioms selector
end Equation
end HigherReconstruction.ResidueDual.Node.Chart

