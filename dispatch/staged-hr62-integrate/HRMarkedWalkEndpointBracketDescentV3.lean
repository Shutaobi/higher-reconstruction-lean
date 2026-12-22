import HigherReconstruction.DiagonalWalkMatrix
import HigherReconstruction.DiagonalSignedCoordinates

/-!
# Native signed bracket descent at the marked chart endpoints

The displayed Cycle terms determine the actual coderivation, not just
its class, by the inverse of the existing signed cycles equivalence.
Use the already proved chainBracket boundary descent, then read the
same signed boundary equation back on Walk. Thus no external Panel,
chosen graph transfer, or graded normalization is used here.

For a graph bracket cycle, audit_restrict_cycle_commutator supplies
the terms equation for its restrictions. The endpoint Frames here are
exactly fullFrame b and frame C.ad, the targets of rightSmall and
leftSmall (and fullFrame b is also the target of atGenerator).
There are two such charts in the marked route. This does not identify
the classOf or abstract bracket of their external P₀ models, and does
not replace the chosen graph restriction by the strict auxiliary map.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open DiagonalTower DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Table
open DiagonalWeights Ordered
open Table.Walk PointRecovery.Morita.Hoch

universe u v
variable {k : Type u} {A : Type v} [Field k] {g : A → ℤ} {D : RawDG k g}
  {U : DiagonalDGA.Algebra.{u,max u v} k} (N : Frame D U) {p q : ℤ}
local notation "B" => (Table.single U)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

def auditSameWordBracket (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    Walk.Cycle B (p+q+1) :=
  toWalk N (D.bar.chainBracket p q (toBar N c) (toBar N d))

theorem audit_bracket_terms_unique (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1))
    (e : Walk.Cycle B (p+q+1))
    (H : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+q+1)=n),
      e.terms w h = Walk.commutator c.terms d.terms w h) :
    e = auditSameWordBracket N c d := by
  apply HigherReconstruction.Characteristic.DiagonalBar.Paint.Signed.ext
  funext x y n w h
  exact (H w h).trans (explicit_commutator N c d w h).symm

theorem audit_bracket_class (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1)) :
    D.bar.cls (p+q) (toBar N (auditSameWordBracket N c d)) =
      D.bar.bracket p q (D.bar.cls p (toBar N c)) (D.bar.cls q (toBar N d)) := by
  let z := D.bar.chainBracket p q (toBar N c) (toBar N d)
  have hz : toBar N (toWalk N z) = z := (cycles N (p+q)).right_inv z
  change D.bar.cls (p+q) (toBar N (toWalk N z)) = _
  rw [hz]
  exact (D.bar.bracket_mk (toBar N c) (toBar N d)).symm

/-- A graph cycle with the literal bracket terms has exactly the
canonical bracket class, without assuming a graded external panel. -/
theorem audit_bracket_class_of_terms (c : Walk.Cycle B (p+1)) (d : Walk.Cycle B (q+1))
    (e : Walk.Cycle B (p+q+1))
    (H : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+q+1)=n),
      e.terms w h = Walk.commutator c.terms d.terms w h) :
    D.bar.cls (p+q) (toBar N e) =
      D.bar.bracket p q (D.bar.cls p (toBar N c)) (D.bar.cls q (toBar N d)) := by
  rw [audit_bracket_terms_unique N c d e H, audit_bracket_class]

theorem audit_bracket_descends {c c' : Walk.Cycle B (p+1)} {d d' : Walk.Cycle B (q+1)}
    (hc : Rel (p:=p) c c') (hd : Rel (p:=q) d d') :
    Rel (p:=p+q) (auditSameWordBracket N c d) (auditSameWordBracket N c' d') := by
  apply (quotient_iff N (p:=p+q) _ _).mp
  have h₀ := (quotient_iff N (p:=p) c c').mpr hc
  have h₁ := (quotient_iff N (p:=q) d d').mpr hd
  exact (audit_bracket_class N c d).trans
    ((congrArg₂ (D.bar.bracket p q) h₀ h₁).trans (audit_bracket_class N c' d').symm)

include N in
/-- By literal readings this applies to the actual restrictions of
ambient representatives, not only to a newly chosen bracket cycle. -/
theorem audit_bracket_descends_of_terms {c c' : Walk.Cycle B (p+1)} {d d' : Walk.Cycle B (q+1)}
    {e e' : Walk.Cycle B (p+q+1)}
    (H : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+q+1)=n),
      e.terms w h = Walk.commutator c.terms d.terms w h)
    (H' : ∀ {x y : Unit} {n : ℤ} (w : Walk B x y) (h : w.deg+(p+q+1)=n),
      e'.terms w h = Walk.commutator c'.terms d'.terms w h)
    (hc : Rel (p:=p) c c') (hd : Rel (p:=q) d d') :
    Rel (p:=p+q) e e' := by
  rw [audit_bracket_terms_unique N c d e H, audit_bracket_terms_unique N c' d' e' H']
  exact audit_bracket_descends N hc hd

#print axioms audit_bracket_terms_unique
#print axioms audit_bracket_class
#print axioms audit_bracket_class_of_terms
#print axioms audit_bracket_descends
#print axioms audit_bracket_descends_of_terms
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
open DiagonalBar.Paint.Signed
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} {p q : ℤ}
set_option maxHeartbeats 1700000
set_option maxRecDepth 6200

theorem audit_ordinary_endpoint_bracket_descends
    {c c' : Walk.Cycle (Table.single (ordinaryAlgebra b)) (p+1)}
    {d d' : Walk.Cycle (Table.single (ordinaryAlgebra b)) (q+1)}
    (hc : Rel (p:=p) c c') (hd : Rel (p:=q) d d') :
    Rel (p:=p+q) (auditSameWordBracket (fullFrame b) c d)
      (auditSameWordBracket (fullFrame b) c' d') :=
  audit_bracket_descends (fullFrame b) hc hd

theorem audit_reduced_endpoint_bracket_descends (C : Chart T b)
    {c c' : Walk.Cycle (Table.single (algebra C.ad)) (p+1)}
    {d d' : Walk.Cycle (Table.single (algebra C.ad)) (q+1)}
    (hc : Rel (p:=p) c c') (hd : Rel (p:=q) d d') :
    Rel (p:=p+q) (auditSameWordBracket (frame C.ad) c d)
      (auditSameWordBracket (frame C.ad) c' d') :=
  audit_bracket_descends (frame C.ad) hc hd

#print axioms audit_ordinary_endpoint_bracket_descends
#print axioms audit_reduced_endpoint_bracket_descends
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
