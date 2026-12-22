import HigherReconstruction.MGSelected
import HigherReconstruction.DiagonalSelectedTwIntrinsic
import HigherReconstruction.NBRoot
import HigherReconstruction.DiagonalBRTVPresentation
import HigherReconstruction.PeifferContactFrame

/-! §5/§7: apply countable descent to the actual full or nested
equivalence of dg worlds, not an unrelated equivalence of singularities.
Each input Raw identifies one enhancement and its residue object;
its restriction to the closed hull is a checked consequence.
No identification of the two residue marks is needed. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart.Equation
open Characteristic.K.HExt.Polar
open Characteristic.K Characteristic.K.HExt
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery.Morita BRTV
open HHPrimitive
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation Characteristic.Unfold
open Characteristic.K.HExt.Unary.Monomial
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle
open Motion Motion.Stokes.Configuration
open ResidueDual.Node.Chart (fixedLabels)
open ResidueDual.Node.Chart.OneWidth

open PointRecovery ContactDescent.Small.SelectedCells.FiniteTw
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt)
open HigherReconstruction.Periodic (Cat)
open PrimeGrowth.Hypersurface
open scoped Classical
universe z
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 260000
set_option maxRecDepth 10000
variable {k I J R S : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing S] [Algebra k S] [IsLocalRing S]
  (E : Equation k I R) (F : Equation k J S) (M : Morse k)
  {X Y : Cat.World.{0,1} k} {i : X.O} {j : Y.O}
  (U : BRTV.Source.Raw (E.split M) (E.chart M) X.B i)
  (V : BRTV.Source.Raw (F.split M) (F.chart M) Y.B j)

/-- All fields concern the original transfer, the target realization,
or the ordinary analytic/rigidity theorems. There is no path, chosen
generator or scalar-descent comparison as input. -/
structure TransferLaws (h l : Type) (K : Type z)
    [Field h] [CharZero h] [Field l] [CharZero l] [Field K] [LinearOrder K] where
  lh : ∀ Y : Live k, LHAt Y (chosenBasis Y)
  u₀ : (E.split M).OperatorAt
  u₁ : (F.split M).OperatorAt
  mixed : ∀ {T : U.singular.supported.Obj}
    (s : ShiftRows U.singular.supported U.singular.marked T), ShiftRows.Native.ObjectLH s
  emb : Universal k h
  charts : Split.GeometricAt h
  unit : Split.COSmany h
  adj : Split.COSat h
  perf : Split.PerfectAt h
  modules : Split.FreeModels h
  sq : (E.split M).o.isSome = true ∨ (F.split M).o.isSome = true → ∃ a : h, a*a = -1
  G : Hoch.Standard.{0,0} h
  μ : Star.Analytic K l
  scalar : l →+* h
  cf : Unsuspend.PropositionA5 μ (fixedLabels (E.split M).residual) ((E.split M).normalized.ordered l)
  ex : Kadeishvili.{0,0} h
  al : Crossing.{0,0} h
  cmp : Uniqueness.{0,0} h
  cos : Graph.COS41.{0,0} h
  dr : (E.split M).o.isSome = true → DRComponentInput h (E.split M).residual
  dr' : DR22 ((E.split M).normalized.ordered h) (fixedLabels (E.split M).residual) (width (E.split M).residual)
  ch : ChevalleyOpen k
  nul : Moser.InverseLimit.AffineNullstellensatz k

variable {h l : Type} {K : Type z} [Field h] [CharZero h] [Field l]
  [CharZero l] [Field K] [LinearOrder K]
  (W : E.TransferLaws F M U h l K)

/-- This is precisely the two restrictions of the ambient comparison
composed with the supplied path in the opposite direction, to match
the convention T=image(E'). -/
def supportedPath (p : Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) :
    OnPerfect V.singular.supported U.singular.supported :=
  ⟨intrinsicPerf _ (V.comparison.eligible (F.split_nz M)),
    intrinsicPerf _ (U.comparison.eligible (E.split_nz M)),
    (V.induced.some.symm.trans p.route.symm).trans U.induced.some⟩

theorem supportedPath_route (p : Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) :
    (E.supportedPath F M U V p).equiv =
      (V.induced.some.symm.trans p.route.symm).trans U.induced.some := rfl

include U V W in
theorem via_closed (p : Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) :
    E.OriginalProfile F M ∧ E.MinimalContact F M ∧
      (∀ d : ℕ, Dimension R d → Dimension S d →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) ∧
      (PrimeGrowth.Three R → PrimeGrowth.Three S →
        Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S)) := by
  let a := E.split M
  let b := F.split M
  obtain ⟨_,par,c⟩ := a.concrete_to_contact b (E.chart M) (F.chart M)
    U.comparison V.comparison (E.split_nz M) (F.split_nz M)
    (E.supportedPath F M U V p) W.lh W.u₀ W.u₁ (fun u => W.mixed u.rows.some)
    W.emb W.charts W.unit W.adj W.perf W.modules W.sq W.G W.μ W.scalar W.cf
    W.ex W.al W.cmp W.cos W.dr W.dr' W.ch W.nul
  have prof := (E.profile_iff F M).mpr ⟨c,(a.parity_iff b).mpr par⟩
  have small := E.exact_minimal F M (FiniteQuotient.Recognition.rootCondition W.nul) prof
  have app (d : ℕ) (x : Dimension R d) (y : Dimension S d) :=
    E.equal_dimension F M x y small
  exact ⟨prof,small,app,fun x y => app 3 (three_chains.mpr x) (three_chains.mpr y)⟩

variable [IsNoetherianRing R] [IsNoetherianRing S]
  {ρ : Cat.Rep k R X.O} {σ : Cat.Rep k S Y.O}
  (g : ρ.Geometry X.G i) (g' : σ.Geometry Y.G j)

include U V W g g' in
theorem via_full (p : Cat.Path X Y) (d : PrimeGrowth.Three R) (e : PrimeGrowth.Three S) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧
      E.OriginalProfile F M ∧ Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  letI := (BRTV.Source.presentation (E.split M) (E.chart M)).residue_finite (E.split M).normalized.chart.h
  letI := (BRTV.Source.presentation (F.split M) (F.chart M)).residue_finite (F.split M).normalized.chart.h
  let q := g.restricted (B:=X.B) (B':=Y.B) g' p
  have w := E.via_closed F M U V W q
  exact ⟨⟨q⟩,w.1,w.2.2.2 d e⟩

include U V W g g' in
theorem via_nested {a : X.O} {b : Y.O} (na : ¬ Module.Free R (ρ.T a))
    (nb : ¬ Module.Free S (σ.T b))
    (p : Cat.Path (Cat.closedWorld X a) (Cat.closedWorld Y b))
    (d : PrimeGrowth.Three R) (e : PrimeGrowth.Three S) :
    Nonempty (Cat.Path (Cat.closedWorld X i) (Cat.closedWorld Y j)) ∧
      E.OriginalProfile F M ∧ Fintype.card I = Fintype.card J ∧ Contact E.F F.F ∧ Nonempty (R ≃ₐ[k] S) := by
  letI := (BRTV.Source.presentation (E.split M) (E.chart M)).residue_finite (E.split M).normalized.chart.h
  letI := (BRTV.Source.presentation (F.split M) (F.chart M)).residue_finite (F.split M).normalized.chart.h
  let q := g.fromThick (B:=X.B) (B':=Y.B) g' na nb p
  have w := E.via_closed F M U V W q
  exact ⟨⟨q⟩,w.1,w.2.2.2 d e⟩

#print axioms supportedPath
#print axioms supportedPath_route
#print axioms via_closed
#print axioms via_full
#print axioms via_nested
end HigherReconstruction.ResidueDual.Node.Chart.Equation
end

