import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedRegrade31

/-! Evaluate the actual lower map and transport a signed sum through
its regrade. The transport has no differential assumption. -/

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

theorem originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h))
    (i : Bool) (J : ℕ) (n : ℤ) (e : n - 1 + 1 = n + 1 - 1)
    (y : M.literalPolyJetHomTerm31 S h i false J (n - 1)) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J n y =
      originalFirstPerturbLiteralJetMixedRegrade31 M h i J e
        (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1) y)) := by
  let g := originalFirstPerturbLiteralJetMixedRegrade31 M h i J e
  let U := originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1)
  have hm : originalFirstPerturbLiteralJetMixedLower31 M h W i J n = g.comp (-U) :=
    originalFirstPerturbLiteralJetMixedLower_eq_neg_regrade31 M h W i J n
  calc
    _ = (g.comp (-U)) y := DFunLike.congr_fun hm y
    _ = _ := rfl

/-- One negative regrade of the sum gives the right product of the
negative regraded first term and the correctly shifted correction. -/
theorem originalFirstPerturbLiteralJetMixedRegrade_neg_pmul_sum31
    (M : Omission T b) (h : S ⊆ T) (i j : Bool) (J : ℕ)
    {p p' r m l t t' : ℤ}
    (ep : p = p') (et : t = t')
    (eP : p + m = t) (eP' : p' + m = t')
    (eC : r + l = t) (eC' : r + l = t') (n : ℤ)
    (x : M.literalPolyJetHomTerm31 S h j false J p)
    (c : M.literalPolyJetHomTerm31 S h i j J m)
    (y : M.literalPolyJetHomTerm31 S h j false J r)
    (dc : M.literalPolyJetHomTerm31 S h i j J l) :
    originalFirstPerturbLiteralJetMixedRegrade31 M h i J et
        (-(M.literalPolyJetPMul31 S h i j false J eP x c +
          _root_.HigherReconstruction.DiagonalWeights.twist (n - 1)
            (M.literalPolyJetPMul31 S h i j false J eC y dc))) =
      M.literalPolyJetPMul31 S h i j false J eP'
        (originalFirstPerturbLiteralJetMixedRegrade31 M h j J ep (-x)) c +
      _root_.HigherReconstruction.DiagonalWeights.twist n
        (M.literalPolyJetPMul31 S h i j false J eC' y dc) := by
  let f := originalFirstPerturbLiteralJetMixedRegrade31 M h i J et
  let a := M.literalPolyJetPMul31 S h i j false J eP x c
  let b := M.literalPolyJetPMul31 S h i j false J eC y dc
  let s := _root_.HigherReconstruction.DiagonalWeights.twist (n - 1) b
  have hA : f (-a) = M.literalPolyJetPMul31 S h i j false J eP'
      (originalFirstPerturbLiteralJetMixedRegrade31 M h j J ep (-x)) c :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul_neg31 M h i j J ep et eP eP' x c
  have hB : f b = M.literalPolyJetPMul31 S h i j false J eC' y dc :=
    originalFirstPerturbLiteralJetMixedRegrade_pmul31 M h i j J rfl et eC eC' y dc
  calc
    _ = f (-(a + s)) := rfl
    _ = f (-a) + f (-s) :=
      (congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J t => f z)
        (neg_add a s)).trans (f.map_add (-a) (-s))
    _ = f (-a) + _root_.HigherReconstruction.DiagonalWeights.twist n (f b) :=
      congrArg (fun z : M.literalPolyJetHomTerm31 S h i false J t' => f (-a) + z)
        (originalFirstPerturbLiteralJetMixedRegrade_neg_twist31 M h i J et n b)
    _ = _ := congrArg₂ (· + ·) hA
      (congrArg (_root_.HigherReconstruction.DiagonalWeights.twist n) hB)

#print axioms originalFirstPerturbLiteralJetMixedLower_neg_regrade_apply31
#print axioms originalFirstPerturbLiteralJetMixedRegrade_neg_pmul_sum31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
