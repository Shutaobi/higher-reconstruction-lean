import HigherReconstruction.HHBarCharLineDelta

set_option linter.unusedSectionVars false

/-! Iterated action on a closed lift of the diagonal unit. Restrict
the chain equation to a normal line, use the vacuum component, and
cancel its regular coordinate. This computes all exterior degrees,
without any presupposed multiplicativity of the characteristic map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (y : cycles ((probeH hb).c ()) 0)
    {A B : SourceEnd k I}

theorem lifted_unit_chain (f : End (Coeff k I) I) :
    DDelta (embedPotential F) (y.val.val f) = y.val.val ((pair (embed_split hb)).D f) := by
  have e : (DiagonalPhi.phi (embed_split hb)).d 0 y.val = 0 := y.property
  have p := congrArg (fun u : (DiagonalPhi.phi (embed_split hb)).X (0+1) => u.val f) e
  change ((DiagonalCurved.hom (pair (embed_split hb)) (DiagonalPhi.diagonal (embedPotential F))).d
    0 y.val).val f = 0 at p
  rw [DiagonalCurved.hom_apply,twist,if_pos (by decide)] at p
  exact sub_eq_zero.mp p

theorem line_step (hc : Clean T b) (h : Switch F T A B)
    (i : Option I) (hi : freeAxis T i) (f : End (Coeff k I) I) :
    line k i (aug (Residual.take (S k I) i (A (y.val.val f)))) =
      line k i (aug (B (y.val.val (dir (S k I) i * f)))) := by
  have e := h i hi (y.val.val f)
  rw [lifted_unit_chain hb y f] at e
  have q := e.trans (((line_pair hb hc i hi f).post y.val.val).post B)
  have u := q aug.toLinearMap
  change line k i (aug (DDelta (embedPotential F) (A (y.val.val f)))) =
    line k i (aug (B (y.val.val ((aTuple i : S k I) • (dir (S k I) i * f))))) at u
  rw [line_vacuum,map_smul y.val.val,map_smul B,map_smul aug,smul_eq_mul,map_mul] at u
  apply sub_eq_zero.mp
  exact line_regular i _ (by rw [mul_sub,u,sub_self])

def observe (A : SourceEnd k I) (f : End (Coeff k I) I) : Periodic k :=
  origin k I (read k I (A (y.val.val f)))

theorem observe_step (hc : Clean T b) (h : Switch F T A B)
    (i : Option I) (hi : freeAxis T i) (f : End (Coeff k I) I) :
    observe hb y (Residual.take (S k I) i * A) f =
      observe hb y B (dir (S k I) i * f) := by
  unfold observe
  rw [Module.End.mul_apply,read_apply,read_apply,← origin_line i,← origin_line i
    (aug (B (y.val.val (dir (S k I) i * f)))),line_step hb y hc h i hi f]

#print axioms lifted_unit_chain
#print axioms line_step
#print axioms observe_step
end HigherReconstruction.Characteristic.K
