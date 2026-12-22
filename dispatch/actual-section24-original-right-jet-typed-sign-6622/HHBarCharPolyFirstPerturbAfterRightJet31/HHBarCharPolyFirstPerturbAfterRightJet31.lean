import HigherReconstruction.HHBarCharPolyFirstPerturbAfterRightLeibniz31
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! Representative formula for the original after cone under the literal
principal jet reduction. There is no differential on the jet pair in this
statement: only the output of the genuine polynomial formula is reduced. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist sign)
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I} {u v : End k I}

private abbrev afterPolyPair31 (S : Finset I) (n : ℤ) :=
  polySpace k S n × polySpace k S (n - 1)

private abbrev afterJetPair31 (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n : ℤ) :=
  M.literalPolyJetHomTerm31 S h false false J n ×
    M.literalPolyJetHomTerm31 S h false false J (n - 1)

private def afterJetPairReduce31 (M : Omission T b) (h : S ⊆ T) (J : ℕ) (n : ℤ) :
    afterPolyPair31 (k := k) S n →+ afterJetPair31 M h J n where
  toFun z := (M.literalPolyJetReduce31 S h false false J n z.1,
    M.literalPolyJetReduce31 S h false false J (n - 1) z.2)
  map_zero' := Prod.ext (map_zero _) (map_zero _)
  map_add' x y := Prod.ext (map_add _ x.1 y.1) (map_add _ x.2 y.2)

private def afterPolyRight31 (S : Finset I) (n m p : ℤ) (e : n + m = p)
    (z : afterPolyPair31 (k := k) S n) (c : polySpace k S m) :
    afterPolyPair31 (k := k) S p :=
  (pmul S e z.1 c, pmul S (show (n - 1) + m = p - 1 by omega) z.2 c)

private def afterJetRight31 (M : Omission T b) (h : S ⊆ T) (J : ℕ)
    (n m p : ℤ) (e : n + m = p)
    (z : afterJetPair31 M h J n) (c : M.literalPolyJetHomTerm31 S h false false J m) :
    afterJetPair31 M h J p :=
  (M.literalPolyJetPMul31 S h false false false J e z.1 c,
    M.literalPolyJetPMul31 S h false false false J (show (n - 1) + m = p - 1 by omega) z.2 c)

private theorem afterJetRight_reduce31 (M : Omission T b) (h : S ⊆ T) (J : ℕ)
    (n m p : ℤ) (e : n + m = p)
    (z : afterPolyPair31 (k := k) S n) (c : polySpace k S m) :
    afterJetPairReduce31 M h J p (afterPolyRight31 S n m p e z c) =
    afterJetRight31 M h J n m p e (afterJetPairReduce31 M h J n z)
      (M.literalPolyJetReduce31 S h false false J m c) := by
  refine Prod.ext ?_ ?_
  · exact (M.literalPolyJetPMul_mk31 S h false false false J e z.1 c).symm
  · exact (M.literalPolyJetPMul_mk31 S h false false false J
      (show (n - 1) + m = p - 1 by omega) z.2 c).symm

private def afterPolyValue31 (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (n : ℤ) (z : afterPolyPair31 (k := k) S n) :
    afterPolyPair31 (k := k) S (n + 1) :=
  (originalFirstPerturbPolynomialUpper31 M h N n z.1,
    originalFirstPerturbPolynomialAttach31 M h n hP.2.1 z.1 +
      originalFirstPerturbPolynomialLower31 M h N n z.2)

private theorem afterJet_map_sign31 {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (q : A →+ B) (n : ℤ) (a : A) : q (sign n a) = sign n (q a) := by
  unfold sign
  split
  · rfl
  · exact map_neg q a

/-- Reduce the signed right differential equation on actual representatives.
Only the coefficient differential on the right has an existing jet name. -/
theorem originalFirstPerturbPolynomialCone_after_right_jet_leibniz31
    (M : Omission T b) (h : S ⊆ T) {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) (n m : ℤ) (x : polySpace k S n) (y : polySpace k S (n - 1))
    (c : polySpace k S m) :
    afterJetPairReduce31 M h J (n + m + 1)
      (afterPolyValue31 M h hP (n + m) (afterPolyRight31 S n m (n + m) rfl (x, y) c)) =
    afterJetRight31 M h J (n + 1) m (n + m + 1) (by omega)
      (afterJetPairReduce31 M h J (n + 1) (afterPolyValue31 M h hP n (x, y)))
      (M.literalPolyJetReduce31 S h false false J m c) +
    sign n (afterJetRight31 M h J n (m + 1) (n + m + 1) (by omega)
      (afterJetPairReduce31 M h J n (x, y))
      ((M.literalPolyJetArrows31 S h false false J).d m
        (M.literalPolyJetReduce31 S h false false J m c))) := by
  let z := afterPolyValue31 M h hP n (x, y)
  let dc := (M.morphisms false false S h).d m c
  let l := afterPolyRight31 S (n + 1) m (n + m + 1) (by omega) z c
  let r := afterPolyRight31 S n (m + 1) (n + m + 1) (by omega) (x, y) dc
  let q := afterJetPairReduce31 M h J (n + m + 1)
  have hp :
      afterPolyValue31 M h hP (n + m) (afterPolyRight31 S n m (n + m) rfl (x, y) c) =
      l + sign n r :=
    originalFirstPerturbPolynomialCone_after_right_leibniz31 M h hP n m x y c
  have hL := afterJetRight_reduce31 M h J (n + 1) m (n + m + 1) (by omega) z c
  have hR := afterJetRight_reduce31 M h J n (m + 1) (n + m + 1) (by omega) (x, y) dc
  have hd :
      (M.literalPolyJetArrows31 S h false false J).d m
          (M.literalPolyJetReduce31 S h false false J m c) =
        M.literalPolyJetReduce31 S h false false J (m + 1) dc :=
    M.literalPolyJetD_reduce31 S h false false J m c
  calc
    _ = q (l + sign n r) := congrArg (fun t => q t) hp
    _ = q l + sign n (q r) :=
      (map_add q l (sign n r)).trans
        (congrArg (fun t : afterJetPair31 M h J (n + m + 1) => q l + t)
          (afterJet_map_sign31 q n r))
    _ = _ := by
      rw [hd]
      exact congrArg₂ (fun t₁ t₂ => t₁ + sign n t₂) hL hR

#print axioms originalFirstPerturbPolynomialCone_after_right_jet_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
