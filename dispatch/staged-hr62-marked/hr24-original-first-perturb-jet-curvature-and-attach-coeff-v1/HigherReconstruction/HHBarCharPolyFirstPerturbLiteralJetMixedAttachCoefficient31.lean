import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedAttach31

/-! Preserve the actual original after attaching coefficient, its closedness
and commutation with the same partial twist under literal jet reduction.
The result is independent of the lower Leibniz and curvature proofs. -/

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
open HigherReconstruction.Characteristic.Envelope.Twist (Perturb)

variable {u v : End k I}

/-- The identical degree-zero left coefficient of the checked attaching entry. -/
def originalFirstPerturbLiteralJetAfterAttachCoeff31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) : M.literalPolyJetHomTerm31 S h false false J 0 :=
  M.literalPolyJetReduce31 S h false false J 0
    ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩

theorem originalFirstPerturbLiteralJetMixedAttach_coeff_read31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (i : Bool) (J : ℕ) (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J n) :
    originalFirstPerturbLiteralJetMixedAttach31 M h hP i J n x =
      M.literalPolyJetPMul31 S h i false false J (show 0 + n = n + 1 - 1 by omega)
        (originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J) x := rfl

theorem originalFirstPerturbLiteralJetAfterAttachCoeff_closed31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    (M.literalPolyJetArrows31 S h false false J).d 0
      (originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J) = 0 := by
  let a : polySpace k S 0 := ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩
  let da : polySpace k S ((0 : ℤ) + 1) := (M.morphisms false false S h).d 0 a
  let q₁ := M.literalPolyJetReduce31 S h false false J ((0 : ℤ) + 1)
  have hClose : da = 0 := by
    apply Subtype.ext
    change (base M h).d (sectionP (1 : _root_.Polynomial k) v) = (0 : k → ordinary k I)
    exact hP.after.closed
  calc
    _ = q₁ da := M.literalPolyJetD_reduce31 S h false false J 0 a
    _ = q₁ 0 := congrArg (fun z : polySpace k S ((0 : ℤ) + 1) => q₁ z) hClose
    _ = _ := q₁.map_zero

theorem originalFirstPerturbLiteralJetAfterAttachCoeff_comm31 (M : Omission T b) (h : S ⊆ T)
    {N : Twist (base M h)}
    (hP : Perturb (Twist.empty (base M h)) N
      (sectionP (_root_.Polynomial.X : _root_.Polynomial k) u) (sectionP 1 v))
    (J : ℕ) :
    let w := M.literalPolyJetReduce31 S h false false J 1 ⟨N.w, N.grade⟩
    let a := originalFirstPerturbLiteralJetAfterAttachCoeff31 M h hP J
    M.literalPolyJetPMul31 S h false false false J (show (1 : ℤ) + 0 = 1 by omega) w a =
      M.literalPolyJetPMul31 S h false false false J (show (0 : ℤ) + 1 = 1 by omega) a w := by
  intro w a
  let wp : polySpace k S 1 := ⟨N.w, N.grade⟩
  let ap : polySpace k S 0 := ⟨sectionP (1 : _root_.Polynomial k) v, hP.2.1⟩
  let eW : (1 : ℤ) + 0 = 1 := by omega
  let eA : (0 : ℤ) + 1 = 1 := by omega
  let q₁ := M.literalPolyJetReduce31 S h false false J 1
  have hComm : pmul S eW wp ap = pmul S eA ap wp := by
    apply Subtype.ext
    change N.w * sectionP (1 : _root_.Polynomial k) v =
      sectionP (1 : _root_.Polynomial k) v * N.w
    exact hP.after.comm
  calc
    _ = q₁ (pmul S eW wp ap) := M.literalPolyJetPMul_mk31 S h false false false J eW wp ap
    _ = q₁ (pmul S eA ap wp) := congrArg (fun z : polySpace k S 1 => q₁ z) hComm
    _ = _ := (M.literalPolyJetPMul_mk31 S h false false false J eA ap wp).symm

#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff31
#print axioms originalFirstPerturbLiteralJetMixedAttach_coeff_read31
#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff_closed31
#print axioms originalFirstPerturbLiteralJetAfterAttachCoeff_comm31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
