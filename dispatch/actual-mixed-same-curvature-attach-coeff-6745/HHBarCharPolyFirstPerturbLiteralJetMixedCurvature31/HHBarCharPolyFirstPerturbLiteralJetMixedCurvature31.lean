import HigherReconstruction.HHBarCharCellFamily
import HigherReconstruction.HHBarCharPolyJetProduct31

/-! The same original partial Maurer--Cartan coefficient after literal
principal jet reduction. This uses the original false-endomorphism
differential, not an assumed twisted square or all-functions quotient. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
  CompletedDiagonalFormal CompletedDiagonalSpecialization DiagonalWeights DiagonalCurved
  DiagonalRect DiagonalExterior ExteriorFiniteBasis DiagonalMixed DiagonalScalar DiagonalTower
  DiagonalOrdinary DiagonalRegularCoefficients DiagonalEnd
open HigherReconstruction.Characteristic.Envelope (Twist)
open HigherReconstruction.Characteristic.DiagonalBar.Prism

universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T S : Finset I}

/-- The exact coefficient already used by the original mixed upper map. -/
def originalFirstPerturbLiteralJetTwistCoeff31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 1 :=
  M.literalPolyJetReduce31 S h false false J 1 ⟨W.w, W.grade⟩

theorem originalFirstPerturbLiteralJetTwistCoeff_mc31 (M : Omission T b) (h : S ⊆ T)
    (W : Twist (base M h)) (J : ℕ) :
    let w := originalFirstPerturbLiteralJetTwistCoeff31 M h W J
    (M.literalPolyJetArrows31 S h false false J).d 1 w +
      M.literalPolyJetPMul31 S h false false false J
        (rfl : (1 : ℤ) + 1 = 1 + 1) w w = 0 := by
  intro w
  let a : polySpace k S 1 := ⟨W.w, W.grade⟩
  let dA : polySpace k S ((1 : ℤ) + 1) := (M.morphisms false false S h).d 1 a
  let pA : polySpace k S ((1 : ℤ) + 1) := pmul S rfl a a
  let q₂ := M.literalPolyJetReduce31 S h false false J ((1 : ℤ) + 1)
  have hMC : dA + pA = 0 := by
    apply Subtype.ext
    change (base M h).d W.w + W.w * W.w = (0 : k → ordinary k I)
    exact W.mc
  have hd : (M.literalPolyJetArrows31 S h false false J).d 1 w = q₂ dA :=
    M.literalPolyJetD_reduce31 S h false false J 1 a
  have hp : M.literalPolyJetPMul31 S h false false false J
      (rfl : (1 : ℤ) + 1 = 1 + 1) w w = q₂ pA :=
    M.literalPolyJetPMul_mk31 S h false false false J rfl a a
  calc
    _ = q₂ dA + q₂ pA := congrArg₂ (· + ·) hd hp
    _ = q₂ (dA + pA) := (q₂.map_add dA pA).symm
    _ = q₂ 0 := congrArg (fun z : polySpace k S ((1 : ℤ) + 1) => q₂ z) hMC
    _ = _ := q₂.map_zero

#print axioms originalFirstPerturbLiteralJetTwistCoeff31
#print axioms originalFirstPerturbLiteralJetTwistCoeff_mc31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
