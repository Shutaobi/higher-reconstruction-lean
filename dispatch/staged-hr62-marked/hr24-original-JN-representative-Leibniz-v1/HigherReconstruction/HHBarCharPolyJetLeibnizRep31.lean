import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The old signed Leibniz identity on actual polynomial representatives
in the literal J_N Hom terms. The whole dg Source is not assumed. -/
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

theorem literalPolyJetD_pmul_reduce31 (M : Omission T b) (S : Finset I) (h : S ⊆ T)
    (i j l : Bool) (N : ℕ) {p q n : ℤ} (e : p + q = n)
    (x : (M.morphisms j l S h).X p) (y : (M.morphisms i j S h).X q) :
    (M.literalPolyJetArrows31 S h i l N).d n
      (M.literalPolyJetPMul31 S h i j l N e
        (M.literalPolyJetReduce31 S h j l N p x) (M.literalPolyJetReduce31 S h i j N q y)) =
    M.literalPolyJetReduce31 S h i l N (n + 1)
      (pmul S (show p + 1 + q = n + 1 by omega) ((M.morphisms j l S h).d p x) y) +
    twist p (M.literalPolyJetReduce31 S h i l N (n + 1)
      (pmul S (show p + (q + 1) = n + 1 by omega) x ((M.morphisms i j S h).d q y))) := by
  have mulRead :
      M.literalPolyJetPMul31 S h i j l N e
        (M.literalPolyJetReduce31 S h j l N p x) (M.literalPolyJetReduce31 S h i j N q y) =
      M.literalPolyJetReduce31 S h i l N n (pmul S e x y) :=
    M.literalPolyJetPMul_mk31 S h i j l N e x y
  have signRead (z : (M.morphisms i l S h).X (n + 1)) :
      M.literalPolyJetReduce31 S h i l N (n + 1) (twist p z) =
        twist p (M.literalPolyJetReduce31 S h i l N (n + 1) z) := by
    unfold twist
    split
    · rfl
    · exact map_neg (M.literalPolyJetReduce31 S h i l N (n + 1)) z
  rw [mulRead, M.literalPolyJetD_reduce31 S h i l N n, M.pleibniz S h i j l e x y,
    map_add, signRead]

#print axioms literalPolyJetD_pmul_reduce31
end HigherReconstruction.Characteristic.K.Axis.Omission
