import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShearChain31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShearInverse31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAfterSquare31

/-! Transport square-zero to the literal before differential using surjectivity
of the actual original shear (the positive unshift is its right inverse).
No before-square premise and no natural transformation are inputs. -/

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

theorem originalFirstPerturbLiteralJetMixedBeforeD_sq31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J (n + 1)
      (originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J n z) = 0 := by
  let y := originalFirstPerturbLiteralJetMixedUnshift31 M h hP i J n z
  let s₀ := originalFirstPerturbLiteralJetMixedShear31 M h hP i J n
  let s₁ := originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1)
  let s₂ := originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1 + 1)
  let a₀ := originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n
  let a₁ := originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J (n + 1)
  let b₀ := originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J n
  let b₁ := originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J (n + 1)
  have hInv : s₀ y = z := (originalFirstPerturbLiteralJetMixedShear_inverse31 M h hP i J n z).2
  have h₀ : b₀ (s₀ y) = s₁ (a₀ y) :=
    originalFirstPerturbLiteralJetMixedShear_chain31 M h hP i J n y
  have h₁ : b₁ (s₁ (a₀ y)) = s₂ (a₁ (a₀ y)) :=
    originalFirstPerturbLiteralJetMixedShear_chain31 M h hP i J (n + 1) (a₀ y)
  have hSq : a₁ (a₀ y) = 0 :=
    originalFirstPerturbLiteralJetMixedAfterD_sq31 M h hP i J n y
  calc
    _ = b₁ (b₀ (s₀ y)) :=
      congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n =>
        b₁ (b₀ p)) hInv.symm
    _ = b₁ (s₁ (a₀ y)) :=
      congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) =>
        b₁ p) h₀
    _ = s₂ (a₁ (a₀ y)) := h₁
    _ = s₂ 0 :=
      congrArg (fun p : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1 + 1) =>
        s₂ p) hSq
    _ = 0 := s₂.map_zero

#print axioms originalFirstPerturbLiteralJetMixedBeforeD_sq31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
