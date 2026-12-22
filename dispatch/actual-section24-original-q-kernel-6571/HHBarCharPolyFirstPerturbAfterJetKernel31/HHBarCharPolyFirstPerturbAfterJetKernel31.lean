import HigherReconstruction.HHBarCharPolyFirstPerturbUpper31
import HigherReconstruction.HHBarCharPolyFirstPerturbAttach31
import HigherReconstruction.HHBarCharPolyFirstPerturbLower31
import HigherReconstruction.HHBarCharPrismPrincipalJetMap31
import HigherReconstruction.HHBarCharPolyJetDifferentialUnit31

/-! Equality modulo the original principal scalar in both input coordinates
is respected by the two outputs of the same original after differential.
No quotient differential is bundled here. -/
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

/-- The actual upper, attaching, and negative shift maps respect the
principal relation in each degree separately, hence also in the signed pair. -/
theorem originalFirstPerturbPolynomialCone_after_jet_eq_of_eq31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (x x' : polySpace k S n) (y y' : polySpace k S (n - 1))
    (hx : M.literalPolyJetReduce31 S h false false J n x =
      M.literalPolyJetReduce31 S h false false J n x')
    (hy : M.literalPolyJetReduce31 S h false false J (n - 1) y =
      M.literalPolyJetReduce31 S h false false J (n - 1) y') :
    (M.literalPolyJetReduce31 S h false false J (n + 1)
        (originalFirstPerturbPolynomialUpper31 M h N n x),
      M.literalPolyJetReduce31 S h false false J (n + 1 - 1)
        (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x +
          originalFirstPerturbPolynomialLower31 M h N n y)) =
    (M.literalPolyJetReduce31 S h false false J (n + 1)
        (originalFirstPerturbPolynomialUpper31 M h N n x'),
      M.literalPolyJetReduce31 S h false false J (n + 1 - 1)
        (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x' +
          originalFirstPerturbPolynomialLower31 M h N n y')) := by
  let C := M.morphisms false false S h
  let r : _root_.Polynomial k := _root_.Polynomial.X ^ J
  have ex : principalScalarReduction31 C r n x = principalScalarReduction31 C r n x' := hx
  have ey : principalScalarReduction31 C r (n - 1) y =
      principalScalarReduction31 C r (n - 1) y' := hy
  have hU := congrArg (principalScalarJetTermMap31 C C r n (n + 1)
    (originalFirstPerturbPolynomialUpper31 M h N n)) ex
  have hA := congrArg (principalScalarJetTermMap31 C C r n (n + 1 - 1)
    (originalFirstPerturbPolynomialAttach31 M h n hP.2.1)) ex
  have hL := congrArg (principalScalarJetTermMap31 C C r (n - 1) (n + 1 - 1)
    (originalFirstPerturbPolynomialLower31 M h N n)) ey
  simp only [principalScalarJetTermMap_mk31] at hU hA hL
  refine Prod.ext hU ?_
  let q := principalScalarReduction31 C r (n + 1 - 1)
  let a := originalFirstPerturbPolynomialAttach31 M h n hP.2.1
  let l := originalFirstPerturbPolynomialLower31 M h N n
  change q (a x + l y) = q (a x' + l y')
  exact (q.map_add _ _).trans
    ((congrArg₂ (· + ·) hA hL).trans (q.map_add _ _).symm)

#print axioms originalFirstPerturbPolynomialCone_after_jet_eq_of_eq31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
