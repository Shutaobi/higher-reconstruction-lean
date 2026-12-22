import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedBeforeD31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShear31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShearUpperRow31
import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedShearLowerEntry31

/-! The original after-to-before mixed jet shear intertwines the two actual
degreewise maps. Only the two literal row identities and their reads are used. -/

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

theorem originalFirstPerturbLiteralJetMixedShear_chain31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ)
    (z : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n) :
    originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J n
        (originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z) =
      originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1)
        (originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z) := by
  let sz := originalFirstPerturbLiteralJetMixedShear31 M h hP i J n z
  let dz := originalFirstPerturbLiteralJetMixedAfterD31 M h hP i J n z
  let bsz := originalFirstPerturbLiteralJetMixedBeforeD31 M h hP i J n sz
  let sdz := originalFirstPerturbLiteralJetMixedShear31 M h hP i J (n + 1) dz
  let d := (M.literalPolyJetArrows31 S h i false J).d n
  let a := originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n
  let l₀ := originalFirstPerturbLiteralJetMixedLower31 M h (Twist.empty (base M h)) i J n
  let l₁ := originalFirstPerturbLiteralJetMixedLower31 M h N i J n
  let negA := originalFirstPerturbLiteralJetMixedShearCoeff31 M h hP J
  let w := M.literalPolyJetPMul31 S h i false false J (show 1 + (n - 1) = n by omega) negA z.2
  have hB := originalFirstPerturbLiteralJetMixedBeforeD_apply31 M h hP i J n sz
  have hS : sz = (z.1 + w, z.2) :=
    originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J n z
  have hSD : sdz.2 = dz.2 := by
    have hProjection :=
      congrArg (fun x : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) => x.2)
        (originalFirstPerturbLiteralJetMixedShear_apply31 M h hP i J (n + 1) dz)
    exact hProjection
  have hD : dz.2 = a z.1 + l₁ z.2 :=
    congrArg (fun x : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) => x.2)
      (originalFirstPerturbLiteralJetMixedAfterD_apply31 M h hP i J n z)
  have hUpper : bsz.1 = sdz.1 := by
    calc
      _ = d sz.1 :=
        congrArg (fun x : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) => x.1) hB
      _ = _ := originalFirstPerturbLiteralJetMixedShear_upper_row31 M h hP i J n z
  have hLower : bsz.2 = sdz.2 := by
    calc
      _ = a sz.1 + l₀ sz.2 :=
        congrArg (fun x : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J (n + 1) => x.2) hB
      _ = a (z.1 + w) + l₀ z.2 :=
        congrArg (fun x : originalFirstPerturbLiteralJetMixedPairTerm31 M h i J n =>
          a x.1 + l₀ x.2) hS
      _ = a z.1 + l₁ z.2 := originalFirstPerturbLiteralJetMixedShear_lower_row31 M h hP i J n z.1 z.2
      _ = _ := (hSD.trans hD).symm
  exact Prod.ext hUpper hLower

#print axioms originalFirstPerturbLiteralJetMixedShear_chain31

end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
