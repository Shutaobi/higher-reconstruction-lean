import HigherReconstruction.HRMarkedNativeCupCohomology
import HigherReconstruction.HRMarkedWalkCupReads
import HigherReconstruction.HRMarkedOriginalGraphCupWitness
import HigherReconstruction.DiagonalSignedExact

/-!
# Witnessed cup on the original marked restrictions, read in native HH⁰

The same literal product witness on the actual original graph gives
the proved native quotient product on both one-object targets. The
same is true for the actual original generator inclusion. This
requires a cycle witness on the source and gives no arbitrary global
Keller/P₀ quasi-isomorphism.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension
open PointRecovery.Morita PointRecovery.Morita.Table Table.Walk
open NativeCup
universe u v
variable {k : Type u} [Field k] {A : Type v} {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U)
local notation "B" => (Table.single U)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

def auditNativeClassOfWalk (c : Walk.Cycle B 0) : D.bar.HH (-1) :=
  D.bar.cls (-1) (toBar N (p:=-1) (zeroUp c))

private theorem sameIndexedCupSymbol {i j : ℤ} (e : i=j) (z : D.bar.cycles i) :
    symbol (cast (congrArg (fun p : ℤ => ↥(D.bar.cycles p)) e) z) = symbol z := by
  subst j
  rfl

theorem audit_witnessed_native_hzero_cup {c d e : Walk.Cycle B 0}
    (h : AuditCupWitness (r:=0) (s:=0) c d e) :
    auditNativeClassOfWalk N e =
      auditNativeHZeroCup D (auditNativeClassOfWalk N c) (auditNativeClassOfWalk N d) := by
  let a := toBar N (p:=-1) (zeroUp c)
  let b := toBar N (p:=-1) (zeroUp d)
  let t := toBar N (p:=-1) (zeroUp e)
  have readE : Reads (p:=-1) N (zeroUp e).terms (auditTensorCup D 0 (symbol a) (symbol b)) := by
    intro x y n w ew
    have e₀ : w.deg+0=n := ew
    have ew' : w.deg+(0+0)=n := by omega
    change Frame.encode N n (e.terms w (n:=n) e₀) =
      auditTensorCup D 0 (symbol a) (symbol b) (spell N w)
    rw [h w (n:=n) ew']
    have ec : w.deg+(((-1 : ℤ)+(-1)+1)+1)=n := by omega
    exact (Reads.audit_walk_cup (k:=k) (p:=-1) (q:=-1)
      (toBar_reads N (p:=-1) (zeroUp c)) (toBar_reads N (p:=-1) (zeroUp d))) w ec
  have eqT : symbol t = auditTensorCup D 0 (symbol a) (symbol b) :=
    Reads.tensor_unique (toBar_reads N (p:=-1) (zeroUp e)) (@readE)
  have ei : (-1 : ℤ)+(-1)+1 = -1 := by decide
  have eqCup : symbol (auditNativeHZeroCycle D a b) = auditTensorCup D 0 (symbol a) (symbol b) :=
    (sameIndexedCupSymbol (D:=D) ei (auditNativeCupCycle D (p:=-1) (q:=-1) a b)).trans
      (audit_native_cup_cycle_symbol D (p:=-1) (q:=-1) a b)
  have eqTT : t = auditNativeHZeroCycle D a b :=
    Splice.symbol_inj (eqT.trans eqCup.symm)
  exact (congrArg (D.bar.cls (-1)) eqTT).trans (audit_native_hzero_cup_mk D a b).symm

#print axioms audit_witnessed_native_hzero_cup
end HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed

namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone DiagonalRegularCoefficients
open PointRecovery PointRecovery.Morita PointRecovery.Morita.Hoch PointRecovery.Morita.Table
open DiagonalBar.Paint.Signed DiagonalBar.NativeCup Table.Walk
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6200

def auditReducedGraphClass (x : Walk.Cycle (gluing C.smallEquivalence).dg 0) :
    (source C.ad).bar.HH (-1) :=
  auditNativeClassOfWalk (frame C.ad) (Cycle.restrict (left_total C.smallArrow) x)

def auditOrdinaryGraphClass (x : Walk.Cycle (gluing C.smallEquivalence).dg 0) :
    (fullSource b).bar.HH (-1) :=
  auditNativeClassOfWalk (fullFrame b) (Cycle.restrict (right_total C.smallArrow) x)

theorem audit_same_graph_hzero_cup
    {c d e : Walk.Cycle (gluing C.smallEquivalence).dg 0}
    (h : AuditCupWitness (r:=0) (s:=0) c d e) :
    (auditReducedGraphClass C e =
      auditNativeHZeroCup (source C.ad) (auditReducedGraphClass C c) (auditReducedGraphClass C d)) ∧
    (auditOrdinaryGraphClass C e =
      auditNativeHZeroCup (fullSource b) (auditOrdinaryGraphClass C c) (auditOrdinaryGraphClass C d)) :=
  ⟨audit_witnessed_native_hzero_cup (frame C.ad) (audit_same_graph_cup_witness C h).1,
    audit_witnessed_native_hzero_cup (fullFrame b) (audit_same_graph_cup_witness C h).2⟩

def auditGeneratorGraphClass (x : Walk.Cycle C.geometry.dg 0) :
    (fullSource b).bar.HH (-1) :=
  auditNativeClassOfWalk (fullFrame b) (Cycle.restrict C.whole_total x)

theorem audit_generator_hzero_cup {c d e : Walk.Cycle C.geometry.dg 0}
    (h : AuditCupWitness (r:=0) (s:=0) c d e) :
    auditGeneratorGraphClass C e =
      auditNativeHZeroCup (fullSource b) (auditGeneratorGraphClass C c) (auditGeneratorGraphClass C d) :=
  audit_witnessed_native_hzero_cup (fullFrame b) (audit_generator_cup_witness C h)

#print axioms audit_same_graph_hzero_cup
#print axioms audit_generator_hzero_cup
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
