import HigherReconstruction.JZCurve
import HigherReconstruction.PeifferContactRead
import HigherReconstruction.NBRoot

/- The actual nonisolated input is already the unpointed path between the two
closed-point dg categories. Do not require a full singularity-category path,
an identification of their residue objects, or a second nonfree comparison. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation

open HHPrimitive Periodic Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
open ContactFormal.HKR.CF.Laurent.Angle PolyComparison.Flow OneWidth
open Moser.AffineZariski Moser.InverseLimit
open D5Contact.Formal.Geometry PeifferBar.Adjoined.Modifying
open PeifferBar.Adjoined.Modifying.OneCurve.Four

universe z
variable {k I J R U : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [CommRing U] [Algebra k R] [Algebra k U] [IsDomain R] [IsDomain U]
  (E : Equation k I R) (F : Equation k J U) (m : Morse k)
  {X Y : Cat.World.{0,1} k} {i : X.O} {j : Y.O}
  {P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k}
  {k' : Type} [Field k'] [CharZero k'] {Z : Type z} [Field Z] [LinearOrder Z]

set_option maxRecDepth 8500 in
set_option maxHeartbeats 2700000 in
/-- Actual same-dimension ring reconstruction from the closed dg path. The §2
input consists of two single-side equation/closed-category frames; §3 is the
original one-width A.5 / DR / descent package, not a residual-contact premise. -/
theorem originalClosedPathToActualRings78
    (x : Cat.SplitFrame P (E.split m) X i) (y : Cat.SplitFrame P (F.split m) Y j)
    (dR : Three R) (dU : Three U)
    (μ : Star.Analytic Z k') (D : Core (k':=k') k)
    (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (graph : Graph.COS41.{0,0} k')
    (dr : (E.split m).normalized.o.isSome = true →
      DRComponentInput k' (E.split m).normalized.residual)
    (law : Motion.Stokes.Configuration.A5 μ (E.orderA5 m) (E.paletteA5 m k'))
    (dr' : DR22 (E.paletteA5 m k') (E.orderA5 m) (width (E.split m).normalized.residual))
    (p : Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j))) :
    Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
      Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  obtain ⟨path⟩ := p
  have roots : HHPrimitive.Block.RootCondition k := HigherReconstruction.FiniteQuotient.Recognition.rootCondition nul
  have read : E.ReadPoint F m := x.point y (sqrt_neg roots) path
  have contact := E.from_A5 F m μ D ch nul graph dr law dr' read
  exact E.finish F m roots dR dU read contact

#print axioms originalClosedPathToActualRings78
end HigherReconstruction.ResidueDual.Node.Chart.Equation
