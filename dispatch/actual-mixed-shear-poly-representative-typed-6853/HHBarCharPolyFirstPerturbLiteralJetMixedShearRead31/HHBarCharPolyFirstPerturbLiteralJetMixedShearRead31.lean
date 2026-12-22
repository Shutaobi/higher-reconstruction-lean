import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbShear31

/-! The exact polynomial reduction of the original mixed shear. Only
this file imports the old polynomial shear map. -/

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
  let x₀ : polySpace k S n := x
  let aP : polySpace k S 1 :=
    ⟨-(sectionP (_root_.Polynomial.X : _root_.Polynomial k) u), ((base M h).gr 1).neg_mem hP.1⟩
  let e : 1 + (n - 1) = n := by omega
  let t : polySpace k S n := pmul S e aP y
  let q := M.literalPolyJetReduce31 S h i false J n
  let q' := M.literalPolyJetReduce31 S h i false J (n - 1)
  let a := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  have hPread : z = (x₀ + t, y) := rfl
  have hA : M.literalPolyJetPMul31 S h i false false J e a (q' y) = q t :=
    M.literalPolyJetPMul_mk31 S h i false false J e aP y
  have h₁ : q x₀ + M.literalPolyJetPMul31 S h i false false J e a (q' y) = q (x₀ + t) :=
    (congrArg (fun w : M.literalPolyJetHomTerm31 S h i false J n => q x₀ + w) hA).trans
      (q.map_add x₀ t).symm
  calc
    _ = (q x₀ + M.literalPolyJetPMul31 S h i false false J e a (q' y), q' y) :=
      originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n (q x₀, q' y)
    _ = (q (x₀ + t), q' y) := Prod.ext h₁ rfl
    _ = _ := congrArg (fun w : polySpace k S n × polySpace k S (n - 1) =>
      (q w.1, q' w.2)) hPread.symm

#print axioms originalFirstPerturbLiteralJetMixedShear_reduce31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
