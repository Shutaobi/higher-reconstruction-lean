import HigherReconstruction.HHBarCharPolyFirstPerturbLiteralJetMixedLower31

/-! Exact reindexing and sign interfaces in the same mixed jet lower entry.
The attachment, right action and differential are not assembled here. -/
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

/-- This is the regrading by equality used in the existing mixed lower entry. -/
def originalFirstPerturbLiteralJetMixedRegrade31 (M : Omission T b) (h : S ⊆ T)
    (i : Bool) (J : ℕ) {p q : ℤ} (e : p = q) :
    M.literalPolyJetHomTerm31 S h i false J p →ₗ[RelativeJetRing k J]
      M.literalPolyJetHomTerm31 S h i false J q := by
  subst q
  exact LinearMap.id

theorem originalFirstPerturbLiteralJetMixedLower_eq_neg_regrade31
    (M : Omission T b) (h : S ⊆ T) (W : Twist (base M h)) (i : Bool) (J : ℕ) (n : ℤ) :
    originalFirstPerturbLiteralJetMixedLower31 M h W i J n =
      (originalFirstPerturbLiteralJetMixedRegrade31 M h i J
        (show n - 1 + 1 = n + 1 - 1 by omega)).comp
        (-(originalFirstPerturbLiteralJetMixedUpper31 M h W i J (n - 1))) := rfl

/-- Express the original right product through degree equalities on both
actual Hom-to-false terms, leaving the mixed coefficient untouched. -/
theorem originalFirstPerturbLiteralJetMixedRegrade_pmul31
    (M : Omission T b) (h : S ⊆ T) (i j : Bool) (J : ℕ)
    {p p' m t t' : ℤ} (ep : p = p') (et : t = t') (e : p + m = t) (e' : p' + m = t')
    (x : M.literalPolyJetHomTerm31 S h j false J p) (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedRegrade31 M h i J et
      (M.literalPolyJetPMul31 S h i j false J e x c) =
      M.literalPolyJetPMul31 S h i j false J e'
        (originalFirstPerturbLiteralJetMixedRegrade31 M h j J ep x) c := by
  subst p'
  subst t'
  rfl

/-- The minus sign of the lower map passes through the first input of the
same product; the incoming homogeneous right coefficient is unchanged. -/
theorem originalFirstPerturbLiteralJetMixedRegrade_pmul_neg31
    (M : Omission T b) (h : S ⊆ T) (i j : Bool) (J : ℕ)
    {p p' m t t' : ℤ} (ep : p = p') (et : t = t') (e : p + m = t) (e' : p' + m = t')
    (x : M.literalPolyJetHomTerm31 S h j false J p) (c : M.literalPolyJetHomTerm31 S h i j J m) :
    originalFirstPerturbLiteralJetMixedRegrade31 M h i J et
      (-(M.literalPolyJetPMul31 S h i j false J e x c)) =
      M.literalPolyJetPMul31 S h i j false J e'
        (originalFirstPerturbLiteralJetMixedRegrade31 M h j J ep (-x)) c := by
  have hn : M.literalPolyJetPMul31 S h i j false J e (-x) c =
      -(M.literalPolyJetPMul31 S h i j false J e x c) :=
    map_neg ((M.literalPolyJetPMul31 S h i j false J e).flip c) x
  exact (congrArg (fun z => originalFirstPerturbLiteralJetMixedRegrade31 M h i J et z)
    hn.symm).trans
    (originalFirstPerturbLiteralJetMixedRegrade_pmul31 M h i j J ep et e e' (-x) c)

/-- The negative differential in the shifted coordinate converts its
degree-n-1 correction to the same degree-n sign as the unshifted coordinate. -/
theorem originalFirstPerturbLiteralJetMixedRegrade_neg_twist31
    (M : Omission T b) (h : S ⊆ T) (i : Bool) (J : ℕ) {p q : ℤ} (e : p = q)
    (n : ℤ) (x : M.literalPolyJetHomTerm31 S h i false J p) :
    originalFirstPerturbLiteralJetMixedRegrade31 M h i J e (-(_root_.HigherReconstruction.DiagonalWeights.twist (n - 1) x)) =
      _root_.HigherReconstruction.DiagonalWeights.twist n (originalFirstPerturbLiteralJetMixedRegrade31 M h i J e x) := by
  let f := originalFirstPerturbLiteralJetMixedRegrade31 M h i J e
  calc
    _ = -(f (_root_.HigherReconstruction.DiagonalWeights.twist (n - 1) x)) := map_neg f _
    _ = -(_root_.HigherReconstruction.DiagonalWeights.twist (n - 1) (f x)) := congrArg Neg.neg (DiagonalWeights.twist_map f (n - 1) x)
    _ = _ := HigherReconstruction.Characteristic.Envelope.sign_shift n (f x)

#print axioms originalFirstPerturbLiteralJetMixedLower_eq_neg_regrade31
#print axioms originalFirstPerturbLiteralJetMixedRegrade_pmul31
#print axioms originalFirstPerturbLiteralJetMixedRegrade_pmul_neg31
#print axioms originalFirstPerturbLiteralJetMixedRegrade_neg_twist31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.Family
