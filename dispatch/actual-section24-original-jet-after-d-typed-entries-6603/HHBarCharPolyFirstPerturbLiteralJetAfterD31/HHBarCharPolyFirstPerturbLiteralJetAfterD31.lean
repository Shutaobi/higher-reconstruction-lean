import HigherReconstruction.HHBarCharPolyFirstPerturbAfterJetKernel31

/-! The degreewise linear map of the original after differential on the
literal principal jet pair. Only its two-coordinate reduction is asserted. -/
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

/-- Descend each of the original three polynomial entries with the actual
principal-scalar map API: upper on the first input, attach and negative
shift on the second output. -/
def originalFirstPerturbLiteralJetAfterD31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) :
    ((M.literalPolyJetArrows31 S h false false J).X n ×
      (M.literalPolyJetArrows31 S h false false J).X (n - 1)) →ₗ[RelativeJetRing k J]
    ((M.literalPolyJetArrows31 S h false false J).X (n + 1) ×
      (M.literalPolyJetArrows31 S h false false J).X (n + 1 - 1)) :=
  let C := M.morphisms false false S h
  let r : _root_.Polynomial k := _root_.Polynomial.X ^ J
  let uJ : (M.literalPolyJetArrows31 S h false false J).X (n) →ₗ[RelativeJetRing k J]
      (M.literalPolyJetArrows31 S h false false J).X (n + 1) :=
    principalScalarJetTermMap31 C C r n (n + 1)
    (originalFirstPerturbPolynomialUpper31 M h N n)
  let aJ : (M.literalPolyJetArrows31 S h false false J).X (n) →ₗ[RelativeJetRing k J]
      (M.literalPolyJetArrows31 S h false false J).X (n + 1 - 1) :=
    principalScalarJetTermMap31 C C r n (n + 1 - 1)
    (originalFirstPerturbPolynomialAttach31 M h n hP.2.1)
  let lJ : (M.literalPolyJetArrows31 S h false false J).X (n - 1) →ₗ[RelativeJetRing k J]
      (M.literalPolyJetArrows31 S h false false J).X (n + 1 - 1) :=
    principalScalarJetTermMap31 C C r (n - 1) (n + 1 - 1)
    (originalFirstPerturbPolynomialLower31 M h N n)
  let fst := LinearMap.fst (RelativeJetRing k J)
    ((M.literalPolyJetArrows31 S h false false J).X n)
    ((M.literalPolyJetArrows31 S h false false J).X (n - 1))
  let snd := LinearMap.snd (RelativeJetRing k J)
    ((M.literalPolyJetArrows31 S h false false J).X n)
    ((M.literalPolyJetArrows31 S h false false J).X (n - 1))
  (uJ.comp fst).prod (aJ.comp fst + lJ.comp snd)

theorem originalFirstPerturbLiteralJetAfterD_reduce31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1)) :
    originalFirstPerturbLiteralJetAfterD31 M h hP J n
      (M.literalPolyJetReduce31 S h false false J n x,
        M.literalPolyJetReduce31 S h false false J (n - 1) y) =
    (M.literalPolyJetReduce31 S h false false J (n + 1)
        (originalFirstPerturbPolynomialUpper31 M h N n x),
      M.literalPolyJetReduce31 S h false false J (n + 1 - 1)
        (originalFirstPerturbPolynomialAttach31 M h n hP.2.1 x +
          originalFirstPerturbPolynomialLower31 M h N n y)) := by
  let C := M.morphisms false false S h
  let r : _root_.Polynomial k := _root_.Polynomial.X ^ J
  have hU := principalScalarJetTermMap_mk31 C C r n (n + 1)
    (originalFirstPerturbPolynomialUpper31 M h N n) x
  have hA := principalScalarJetTermMap_mk31 C C r n (n + 1 - 1)
    (originalFirstPerturbPolynomialAttach31 M h n hP.2.1) x
  have hL := principalScalarJetTermMap_mk31 C C r (n - 1) (n + 1 - 1)
    (originalFirstPerturbPolynomialLower31 M h N n) y
  refine Prod.ext hU ?_
  exact (congrArg₂ (· + ·) hA hL).trans
    ((M.literalPolyJetReduce31 S h false false J (n + 1 - 1)).map_add _ _).symm

#print axioms originalFirstPerturbLiteralJetAfterD31
#print axioms originalFirstPerturbLiteralJetAfterD_reduce31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
