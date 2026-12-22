import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRightBilinear31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! Both original polynomial-coordinate memberships of every mixed right
arrow are preserved by the same literal jet action, with its actual
source and destination labels. No differential or new action is defined. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

theorem originalFirstPerturbLiteralJetMixedRightBilinear_reduce31
    (M : Omission T b) (h : S ⊆ T) (i j : Bool) (J : ℕ)
    (n m p : ℤ) (e : n + m = p)
    (c : (M.morphisms i j S h).X m)
    (x : (M.morphisms j false S h).X n)
    (y : (M.morphisms j false S h).X (n - 1)) :
    originalFirstPerturbLiteralJetMixedRightBilinear31 M h i j J n m p e
        (M.literalPolyJetReduce31 S h i j J m c)
        (M.literalPolyJetReduce31 S h j false J n x,
          M.literalPolyJetReduce31 S h j false J (n - 1) y) =
      (M.literalPolyJetReduce31 S h i false J p (pmul S e x c),
        M.literalPolyJetReduce31 S h i false J (p - 1)
          (pmul S (show (n - 1) + m = p - 1 by omega) y c)) :=
  (originalFirstPerturbLiteralJetMixedRightBilinear_eval31 M h i j J n m p e
    (M.literalPolyJetReduce31 S h i j J m c)
    (M.literalPolyJetReduce31 S h j false J n x,
      M.literalPolyJetReduce31 S h j false J (n - 1) y)).trans
    (Prod.ext (M.literalPolyJetPMul_mk31 S h i j false J e x c)
      (M.literalPolyJetPMul_mk31 S h i j false J
        (show (n - 1) + m = p - 1 by omega) y c))

#print axioms originalFirstPerturbLiteralJetMixedRightBilinear_reduce31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
