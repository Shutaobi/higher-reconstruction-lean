import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRegrade31
import HigherReconstruction.HHBarCharPolyJetMixedDifferential31
import HigherReconstruction.HHBarCharPolyJetAssoc31

/-! The exact mixed negative shift in the same partial twist. The degree
n-1 identity is obtained from the actual mixed differential and product
directly, not from an admitted mixed upper Leibniz theorem. -/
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

/-- The original negative shift satisfies the mixed right law in its total
pair degree n, although the actual lower coordinate is read in degree n-1. -/
theorem originalFirstPerturbLiteralJetMixedLower_right_leibniz31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i j : Bool) (J : ℕ) (n m : ℤ)
    (y : M.literalPolyJetHomTerm31 S h j false J (n - 1))
    (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J (n + m)
      (M.literalPolyJetPMul31 S h i j false J (show (n - 1) + m = n + m - 1 by omega) y c) =
    M.literalPolyJetPMul31 S h i j false J
      (show (n + 1 - 1) + m = n + m + 1 - 1 by omega)
      (originalFirstPerturbLiteralJetMixedLower31 M h W j J n y) c +
    _root_.HigherReconstruction.DiagonalWeights.twist n
      (M.literalPolyJetPMul31 S h i j false J
        (show (n - 1) + (m + 1) = n + m + 1 - 1 by omega)
        y ((M.literalPolyJetArrows31 S h i j J).d m c)) := by
  let w : M.literalPolyJetHomTerm31 S h false false J 1 :=
    M.literalPolyJetReduce31 S h false false J 1 ⟨W.w, W.grade⟩
  let eY : (n - 1) + m = n + m - 1 := by omega
  let yC := M.literalPolyJetPMul31 S h i j false J eY y c
  let dy := (M.literalPolyJetArrows31 S h j false J).d (n - 1) y
  let wy := M.literalPolyJetPMul31 S h j false false J (show 1 + (n - 1) = n - 1 + 1 by omega) w y
  let U := originalFirstPerturbLiteralJetMixedUpper31 M h W j J (n - 1) y
  let dc := (M.literalPolyJetArrows31 S h i j J).d m c
  let eP : (n - 1 + 1) + m = n + m - 1 + 1 := by omega
  let eC : (n - 1) + (m + 1) = n + m - 1 + 1 := by omega
  let R : M.literalPolyJetHomTerm31 S h j false J (n - 1 + 1) →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J (n + m - 1 + 1) :=
    (M.literalPolyJetPMul31 S h i j false J eP).flip c
  let s := M.literalPolyJetPMul31 S h i j false J eC y dc
  have hd : (M.literalPolyJetArrows31 S h i false J).d (n + m - 1) yC =
      R dy + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s :=
    M.literalPolyJetD_pmul31 S h i j false J eY y c
  have hw : M.literalPolyJetPMul31 S h i false false J
      (show 1 + (n + m - 1) = n + m - 1 + 1 by omega) w yC = R wy :=
    (M.literalPolyJetPMul_assoc31 S h i j false false J
      (show 1 + (n - 1) = n - 1 + 1 by omega) eP w y c).symm
  have hU : originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m - 1) yC =
      R U + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s := by
    change (M.literalPolyJetArrows31 S h i false J).d (n + m - 1) yC +
        M.literalPolyJetPMul31 S h i false false J
          (show 1 + (n + m - 1) = n + m - 1 + 1 by omega) w yC =
        R (dy + wy) + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s
    calc
      _ = (R dy + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s) + R wy :=
        congrArg₂ (· + ·) hd hw
      _ = (R dy + R wy) + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s :=
        add_right_comm _ _ _
      _ = _ := congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J (n + m - 1 + 1) =>
        z + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s) (R.map_add dy wy).symm
  let eI : n + m - 1 + 1 = n + m + 1 - 1 := by omega
  let eJ : n - 1 + 1 = n + 1 - 1 := by omega
  let eP' : (n + 1 - 1) + m = n + m + 1 - 1 := by omega
  let eC' : (n - 1) + (m + 1) = n + m + 1 - 1 := by omega
  let gI := originalFirstPerturbLiteralJetMixedRegrade31 M h i J eI
  let gJ := originalFirstPerturbLiteralJetMixedRegrade31 M h j J eJ
  have hLI : originalFirstPerturbLiteralJetMixedLower31 M h W i J (n + m) yC =
      gI (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m - 1) yC)) :=
    DFunLike.congr_fun (originalFirstPerturbLiteralJetMixedLower_eq_neg_regrade31 M h W i J (n + m)) yC
  have hLJ : originalFirstPerturbLiteralJetMixedLower31 M h W j J n y = gJ (-U) :=
    DFunLike.congr_fun (originalFirstPerturbLiteralJetMixedLower_eq_neg_regrade31 M h W j J n) y
  have hP : gI (-(R U)) = M.literalPolyJetPMul31 S h i j false J eP' (gJ (-U)) c :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul_neg31 M h i j J eJ eI eP eP' U c
  have hC : gI s = M.literalPolyJetPMul31 S h i j false J eC' y dc :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul31 M h i j J rfl eI eC eC' y dc
  calc
    _ = gI (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n + m - 1) yC)) := hLI
    _ = gI (-(R U + _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s)) :=
      congrArg (fun z => gI (-z)) hU
    _ = gI (-(R U)) + gI (-(_root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s)) :=
      (congrArg (fun z => gI z) (neg_add (R U) (_root_.HigherReconstruction.DiagonalWeights.twist (n - 1) s))).trans
        (gI.map_add _ _)
    _ = M.literalPolyJetPMul31 S h i j false J eP' (gJ (-U)) c +
        _root_.HigherReconstruction.DiagonalWeights.twist n (gI s) :=
      congrArg₂ (· + ·) hP (originalFirstPerturbLiteralJetMixedRegrade_neg_twist31 M h i J eI n s)
    _ = _ := congrArg₂ (· + ·)
      (congrArg (fun z => M.literalPolyJetPMul31 S h i j false J eP' z c) hLJ.symm)
      (congrArg (_root_.HigherReconstruction.DiagonalWeights.twist n) hC)

#print axioms originalFirstPerturbLiteralJetMixedLower_right_leibniz31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
