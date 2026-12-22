import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterD31
import HigherReconstruction.HHBarCharPolyFirstPerturbShear31

/-! The graded shear using the original negative polynomial coefficient of
the same first Perturb, read on each actual incoming Bool jet pair. No
before-cochain or chain map is inferred. -/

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

def originalFirstPerturbLiteralJetMixedShearCoeff31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 1 :=
  M.literalPolyJetReduce31 S h false false J 1
    ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩

/-- This graded map has the orientation of the old after-to-before
shear; its only non-diagonal entry is the same negative left coefficient. -/
def originalFirstPerturbLiteralJetMixedShear31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) :
    originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n →ₗ[RelativeJetRing k J]
      originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n :=
  let f := LinearMap.fst (RelativeJetRing k J)
    (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let g := LinearMap.snd (RelativeJetRing k J)
    (M.literalPolyJetHomTerm31 S h i false J n) (M.literalPolyJetHomTerm31 S h i false J (n - 1))
  let A := M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
    (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J)
  (f + A.comp g).prod g

theorem originalFirstPerturbLiteralJetMixedShear_apply31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z =
      (z.1 + M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega)
        (originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J) z.2, z.2) := rfl

/-- On either original incoming polynomial Hom, the same jet shear
reduces the already checked polynomial map, not a different lift. -/
theorem originalFirstPerturbLiteralJetMixedShear_reduce31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (x : (M.morphisms i false S h).X n)
    (y : (M.morphisms i false S h).X (n - 1)) :
    let z := originalFirstPerturbPolynomialShear31 M h n hP.1 (x, y)
    originalFirstPerturbLiteralJetMixedShear31 M h hP i J n
      (M.literalPolyJetReduce31 S h i false J n x,
        M.literalPolyJetReduce31 S h i false J (n - 1) y) =
      (M.literalPolyJetReduce31 S h i false J n z.1,
        M.literalPolyJetReduce31 S h i false J (n - 1) z.2) := by
  intro z
  let aP : polySpace k S 1 :=
    ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩
  let e : 1 + (n - 1) = n := by omega
  let q := M.literalPolyJetReduce31 S h i false J n
  let q' := M.literalPolyJetReduce31 S h i false J (n - 1)
  let a := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  have hA : M.literalPolyJetPMul31 S h i false false J e a (q' y) = q (pmul S e aP y) :=
    M.literalPolyJetPMul_mk31 S h i false false J e aP y
  calc
    _ = (q x + M.literalPolyJetPMul31 S h i false false J e a (q' y), q' y) :=
      originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n (q x, q' y)
    _ = (q x + q (pmul S e aP y), q' y) :=
      Prod.ext (congrArg (fun w : M.literalPolyJetHomTerm31 S h i false J n => q x + w) hA) rfl
    _ = _ := Prod.ext (q.map_add x (pmul S e aP y)).symm rfl

#print axioms originalFirstPerturbLiteralJetMixedShearCoeff31
#print axioms originalFirstPerturbLiteralJetMixedShear31
#print axioms originalFirstPerturbLiteralJetMixedShear_apply31
#print axioms originalFirstPerturbLiteralJetMixedShear_reduce31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
