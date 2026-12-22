import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Actual homogeneous arity slots over the literal J_N. The first
vertex is the target, as in the original two-color path; input degrees
are suspended. No family Hochschild differential is supplied. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.Omission
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I}
variable (M : Omission T b) (S : Finset I) (h : S ⊆ T) (N : ℕ)

open scoped BigOperators

structure literalJetHochWordIndex31 (m : ℕ) where
  vertex : Fin (m + 1) → Bool
  suspended : Fin m → ℤ

def literalJetHochUnaryIndex31 (i j : Bool) (q : ℤ) : literalJetHochWordIndex31 1 where
  vertex r := if r.val = 0 then j else i
  suspended _ := q - 1

abbrev literalPolyJetHochInput31 {m : ℕ} (w : literalJetHochWordIndex31 m) (r : Fin m) :=
  (M.literalPolyJetArrows31 S h (w.vertex r.succ) (w.vertex r.castSucc) N).X (w.suspended r + 1)

def literalJetHochOutputDegree31 {m : ℕ} (w : literalJetHochWordIndex31 m) (p : ℤ) : ℤ :=
  p + (∑ r : Fin m, w.suspended r) + 1

abbrev literalPolyJetHochMultilinear31 {m : ℕ} (w : literalJetHochWordIndex31 m) (p : ℤ) :=
  MultilinearMap (RelativeJetRing k N) (fun r : Fin m => M.literalPolyJetHochInput31 S h N w r)
    ((M.literalPolyJetArrows31 S h (w.vertex (Fin.last m)) (w.vertex 0) N).X
      (literalJetHochOutputDegree31 w p))

theorem literalJetHochUnaryInputIndex31 (i j : Bool) (q : ℤ) :
    let w := literalJetHochUnaryIndex31 i j q
    w.vertex (0 : Fin 1).succ = i ∧ w.vertex (0 : Fin 1).castSucc = j ∧ w.suspended 0 + 1 = q := by
  refine ⟨rfl, rfl, ?_⟩
  change q - 1 + 1 = q
  omega

theorem literalJetHochUnaryOutputIndex31 (i j : Bool) (p q : ℤ) :
    let w := literalJetHochUnaryIndex31 i j q
    w.vertex (Fin.last 1) = i ∧ w.vertex 0 = j ∧ literalJetHochOutputDegree31 w p = p + q := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [literalJetHochOutputDegree31, literalJetHochUnaryIndex31, Fin.sum_univ_one]
  omega

#print axioms literalPolyJetHochMultilinear31
#print axioms literalJetHochUnaryInputIndex31
#print axioms literalJetHochUnaryOutputIndex31
end HigherReconstruction.Characteristic.K.Axis.Omission
