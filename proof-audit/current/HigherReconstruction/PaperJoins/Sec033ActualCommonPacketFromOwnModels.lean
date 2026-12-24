import HigherReconstruction.PaperJoins.Sec033ActualCommonPacketSameTwoArrows
import HigherReconstruction.PaperJoins.Sec033ActualRelabelledKoszulArrowMarkedRows
import HigherReconstruction.PaperJoins.Sec033ActualComposedTwoArrowsStrictRows
import HigherReconstruction.PaperJoins.Sec033ActualHeterogeneousRouteBeforeRelative

/-! The common marked coefficient packet on exactly the chosen original
M and N, using the actual strict period-linear relative Route E.
The right endpoint arrow is literally N.arrow.compose E.
Only the source labels are renamed to the finite degree fibres required
by the existing Packet and its actual inverse matrices. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.Bridge
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.HExt Characteristic.K.HExt.KoszulModel
open Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open Characteristic.Unfold
open scoped Classical
variable {k S T I B : Type} [Field k] [Finite S]
    [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    {d : Bool} {a : I→P k I} {b : B→P k B}
    {g : S→ℤ} {h : T→ℤ}
    {m : Ops k (S×ℤ)} {r : Ops k (T×ℤ)}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem actualStrictCommonPacketFromOwnModels33
    (M : KoszulModel.Minimal a d (wt d g) m)
    (N : KoszulModel.Minimal b d (wt d h) r)
    (u : S×ℤ) (v : T×ℤ) (hu : Characteristic.K.HExt.Unary.Monomial.Graph.WithUnit u M) (hv : Characteristic.K.HExt.Unary.Monomial.Graph.WithUnit v N)
    (m0 : m []=0)
    (mg : ∀ w i,i∈(m w).support → wt d g i=degree (wt d g) w+1)
    (mb : RelativePeriodArray33 (factor d) m)
    (MF : RelativePeriodArray33 (factor d) M.arrow.f)
    (NF : RelativePeriodArray33 (factor d) N.arrow.f)
    (E : Route (wt d g) (wt d h) m r)
    (eb : RelativePeriodArray33 (factor d) E.terms) (es : Strict u v E.terms)
    (f : P k I) (f' : P k B) (sp : Splits f a) (sq : Splits f' b)
    (da : HExt.Deep a) (db : HExt.Deep b) :
    let e := actualDegreeLabelEquiv33 d g
    let sigma := actualDegreeLabelShift33 d g
    ∃ D : Packet k I B d (ActualDegreeLabel33 d g),
      D.m=opsRelabel33 e m ∧
      D.left.f=f ∧ D.left.b=a ∧ D.right.f=f' ∧ D.right.b=b ∧
      D.left.out=Reverse.readings (arrowRelabel33 M.arrow e) ∧
      D.right.out=Reverse.readings (arrowRelabel33 (N.arrow.compose E) e) ∧
      D.Valid ∧ D.StrictPeriodMarked33 sigma (e.symm u) := by
  let e := actualDegreeLabelEquiv33 d g
  let sigma := actualDegreeLabelShift33 d g
  let L := arrowRelabel33 M.arrow e
  let R := arrowRelabel33 (N.arrow.compose E) e
  have hm : Small.Minimal (wt d g) m :=
    ⟨m0,M.vanishes,mg,fun w=>LinearMap.congr_fun M.squares (word w)⟩
  have hg : (wt d g)∘e=susp (ActualDegreeLabel33 d g) :=
    funext (actualDegreeLabel_grade33 d g)
  have rb : RelativePeriodArray33 (factor d) (N.arrow.compose E).f :=
    Route.before_relative33 d g h (KoszulModel.g (k:=k) (I:=B)) E N.arrow.f
      eb NF N.arrow.grade N.arrow.empty
  have hp : MarkedSourceRows33 sigma (opsRelabel33 e m) :=
    reindexedSourcePeriod33 g mb
  have lp : MarkedActualOutRows33 sigma (Reverse.readings L) :=
    reindexedArrowPeriod33 g M.arrow MF
  have rp : MarkedActualOutRows33 sigma (Reverse.readings R) :=
    reindexedArrowPeriod33 g (N.arrow.compose E) rb
  have lu : ActualOutStrict33 (e.symm u) (Reverse.readings L) :=
    reindexedStrictRows33 M.arrow e u (Reverse.readings_strict33 M u hu)
  have ru : ActualOutStrict33 (e.symm u) (Reverse.readings R) :=
    reindexedStrictRows33 (N.arrow.compose E) e u (compose_readings_strict33 E N hv es)
  exact actualStrictCommonPacketOfTwoArrows33 ((wt d g)∘e) hg
    (opsRelabel33 e m) (minimal_relabel33 e _ m hm) sigma (e.symm u)
    (sourceUnital_relabel33 e _ u m hu.source) hp f f' a b sp sq da db L R lp rp lu ru

#print axioms actualStrictCommonPacketFromOwnModels33
end HigherReconstruction.ContactDescent.Small.Bridge
