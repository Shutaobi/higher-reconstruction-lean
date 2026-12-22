import HigherReconstruction.JLPoint
import HigherReconstruction.JLReflect

/-!
# §7.4 return from one registered analytic triple to the same two bases
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four
open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart
variable {I k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup M] [Module R M] (E : Equation k I R)
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 140000
local notation "S₄" => MvPowerSeries I k

open HHPrimitive COS Periodic FiniteQuotient.Standard
open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)
open HHBarMap HHBarMap.DGSide PeriodFold Fibre.MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
set_option maxRecDepth 16000
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 360000
variable [CharZero k] [Fintype I] [DecidableEq I] [IsLocalRing R] [IsDomain R]
  [IsAdicComplete (maximalIdeal R) R] [Module k M] [IsScalarTower k R M]
  {E} (X : Evidence E M) (t : IW223.{0})
  (K : Cat.Perfect.{0,1} k) (iw : NCCR.IW.Criterion k)
  (m : Morse k) (P : PointRecovery.Morita.Hoch.Panels.{0,0,1} k)
namespace Evidence

variable {I' U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U] [IsDomain U]
    [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N]
    [IsAdicComplete (maximalIdeal U) U] [Fintype I'] [DecidableEq I']
    {F : Equation k I' U} (Y : Evidence F N)
    (x : X.Marked t K iw m P) (y : Y.Marked t K iw m P)
    (φ : Stable R M ≃ₐ[k] Stable U N)
    (cos :
        letI := noetherian E
        letI := X.input.finite
        letI := X.input.noFree
        let A := X.order t
        letI : Algebra k A.S := X.input.coeff
        letI : IsScalarTower k A.S R := X.input.base
        letI : Module A.S M := X.input.action
        letI : IsScalarTower A.S R M := X.input.tower
        letI : IsScalarTower k A.S M := X.input.scalar
        x.envelope) (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
    (brown : ¬ Isolated R → Single.Listed k (Stable R M))


open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison
universe v w z
variable {C₀ : Type v} [Field C₀] [CharZero C₀] {A' : Type w} {B' : Type z}
  [Field A'] [Field B']
  {T : Palette C₀ (E.split m).normalized.residual}
  {U' : Palette C₀ (F.split m).normalized.residual}
  {D : Family A' T} {G : Family B' U'}
  {o : Labels (E.split m).normalized.residual} {W : ℕ}
  (H : E.Selector F m D G)
  (graph : Graph.COS41.{v,v} C₀)
  (Q : PolyComparison.Comparison T o W) (inj : Function.Injective Q.pi₀)
  (large : 3*((Fintype.card (E.split m).normalized.residual:ℤ)+1) < (W:ℤ))
  (dr : (E.split m).normalized.o.isSome = true →
    DRComponentInput C₀ (E.split m).normalized.residual)

include graph inj large dr in
/-- The input is only one origin equality and one target component for
the strict unary map of the chosen comparison. The exact same Q carries
those reads and the π₀-injectivity check. The mark criterion and the
existential reconstruction are returned together. -/
theorem from_endpoint (read :
    (H.once ch nul (X.point_marked t K iw m P Y x y φ cos ch nul brown)).Boundary Q) :
    letI := noetherian E
    letI := X.input.finite
    letI := X.input.noFree
    let A := X.order t
    letI : Algebra k A.S := X.input.coeff
    letI : IsScalarTower k A.S R := X.input.base
    letI : Module A.S M := X.input.action
    letI : IsScalarTower A.S R M := X.input.tower
    letI : IsScalarTower k A.S M := X.input.scalar
    letI := noetherian F
    letI := Y.input.finite
    letI := Y.input.noFree
    let B := Y.order t
    letI : Algebra k B.S := Y.input.coeff
    letI : IsScalarTower k B.S U := Y.input.base
    letI : Module B.S N := Y.input.action
    letI : IsScalarTower B.S U N := Y.input.tower
    letI : IsScalarTower k B.S N := Y.input.scalar
    (Isolated R ↔ Isolated U) ∧ (fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
        x.bridge.corresponds y.bridge (OneCurve.stated φ)) ∧
    (∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k, OneCurve.Origin φ ψ ∧
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧ x.bridge.corresponds y.bridge ψ) ∧
    Nonempty (Cat.Path x.realized.world y.realized.world) ∧ E.ReadPoint F m ∧
    Fintype.card (E.pairIndex m) = Fintype.card (F.pairIndex m) ∧
    Characteristic.K.HExt.Polar.Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] U) := by
  exact X.reconstruct_marked t K iw m P Y x y φ cos ch nul brown
    (fun r => H.from_one ch nul r graph Q inj large dr read)

#print axioms from_endpoint

end Evidence
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OneCurve.Four

