import HigherReconstruction.HHBarCharPolyFirstPerturbUnshift31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The original first unshift on representatives of the literal jet terms
in its two polynomial coordinates. No after-twist differential is identified
with the base differential. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

/-- Reduction of the literal unshift is the two-coordinate expression with
the same reduced sectionP X u and the actual principal jet product. -/
theorem originalFirstPerturbPolynomialUnshift_jet_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    let a : polySpace k S 1 := ⟨sectionP (_root_.Polynomial.X : _root_.Polynomial k) u, hP.1⟩
    let z := originalFirstPerturbPolynomialUnshift31 M h n hP.1 (x, y)
    (M.literalPolyJetReduce31 S h false false J n z.1,
      M.literalPolyJetReduce31 S h false false J (n - 1) z.2) =
    (M.literalPolyJetReduce31 S h false false J n x +
      M.literalPolyJetPMul31 S h false false false J (show 1 + (n - 1) = n by omega)
        (M.literalPolyJetReduce31 S h false false J 1 a)
        (M.literalPolyJetReduce31 S h false false J (n - 1) y),
      M.literalPolyJetReduce31 S h false false J (n - 1) y) := by
  intro a z
  refine Prod.ext ?_ rfl
  let e : 1 + (n - 1) = n := by omega
  change M.literalPolyJetReduce31 S h false false J n (x + pmul S e a y) =
    M.literalPolyJetReduce31 S h false false J n x +
      M.literalPolyJetPMul31 S h false false false J e
        (M.literalPolyJetReduce31 S h false false J 1 a)
        (M.literalPolyJetReduce31 S h false false J (n - 1) y)
  have hm := M.literalPolyJetPMul_mk31 S h false false false J e a y
  exact ((M.literalPolyJetReduce31 S h false false J n).map_add x (pmul S e a y)).trans
    (congrArg (fun w : M.literalPolyJetHomTerm31 S h false false J n =>
      M.literalPolyJetReduce31 S h false false J n x + w) hm.symm)

#print axioms originalFirstPerturbPolynomialUnshift_jet_read31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
