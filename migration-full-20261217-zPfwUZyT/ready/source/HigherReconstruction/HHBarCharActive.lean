import HigherReconstruction.HHBarCharStraighten
import HigherReconstruction.HHBarCharDetect
import HigherReconstruction.HHBarCharPair

/-! A cycle's constant exterior part has no active coordinate factors.
No choice of adapted basis of one-cycles or claim of multiplicative
generation of the Koszul homology is needed. -/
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
open KoszulExteriorCone FormalSeriesPartial KoszulHessian

omit [CharZero k] in
theorem series_relation (x : Form k I) (hx : contract (KoszulHessian.row (diagonalWeight F)) x = 0)
    (q : ℤ) :
    aug (Residual.take (Target k I) none x) q * F +
      ∑ i, aug (Residual.take (Target k I) (some i) x) q * coordDeriv (R:=k) i F = 0 := by
  have h := Residual.relation (diagonalWeight F) x hx
  rw [Fintype.sum_option] at h
  have t := congrArg (fun y : Target k I => y (1+q)) h
  dsimp only at t
  rw [Finsupp.add_apply,Finsupp.finset_sum_apply,Finsupp.zero_apply] at t
  simp only [diagonalWeight,AddMonoidAlgebra.single_mul_apply,neg_add_cancel_left] at t
  simpa only [mul_comm] using t

theorem active_zero {T : Finset I} (hm : Flow.Maximal T F) (j : I) (hj : j ∉ T)
    (z : Form k I) (hz : contract (KoszulHessian.row (diagonalWeight F)) z = 0) :
    Residual.take (Periodic k) (some j) (constant k I z) = 0 := by
  refine Residual.eliminate (origin k I) (KoszulHessian.row (diagonalWeight F)) (some j) ?_ z hz
  intro x hx
  ext q
  rw [origin_coeff]
  change constantCoeff _ = 0
  exact Flow.maximality j hm _ (fun i => aug (Residual.take (Target k I) (some i) x) q)
    (series_relation x hx q) hj

def freeAxis (T : Finset I) : Option I → Prop
  | none => True
  | some i => i ∈ T

theorem support {T : Finset I} (hm : Flow.Maximal T F)
    (x : cycles (DiagonalForms.complex F) n)
    (Q : Residual.Forms (Periodic k) (Option I) → Prop)
    (one : Q 1) (add : ∀ x y, Q x → Q y → Q (x+y))
    (smul : ∀ r : Periodic k, ∀ x, Q x → Q (r • x))
    (step : ∀ i, freeAxis T i → ∀ z, Q z → Q (Residual.put (Periodic k) i z)) :
    Q (constant k I x.val.val) := by
  apply Residual.supported (freeAxis T) Q one add smul step
  rintro (_|j) hj
  · exact (hj trivial).elim
  · exact active_zero hm j hj x.val.val (DiagonalForms.closed F x)

#print axioms series_relation
#print axioms active_zero
#print axioms support
end HigherReconstruction.Characteristic.K
