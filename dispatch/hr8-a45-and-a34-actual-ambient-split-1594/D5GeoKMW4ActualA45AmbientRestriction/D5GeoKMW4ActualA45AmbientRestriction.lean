import D5GeoKMW4A45AmbientTransport

/-! Combined ambient comparison; its coefficients and ratio transport are verified separately. -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
open W4Universal
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance a45SplitFinishFourthRing : CommRing (FourthPivot c i) :=
  Ideal.Quotient.commRing (fourthPivotIdeal c i)
local instance a45SplitFinishFourthSelf : Module (FourthPivot c i) (FourthPivot c i) :=
  @Semiring.toModule (FourthPivot c i) (Ideal.Quotient.semiring (fourthPivotIdeal c i))
local instance a45SplitFinishFourthAction : DistribMulAction (FourthPivot c i) (FourthPivot c i) :=
  (a45SplitFinishFourthSelf c i).toDistribMulAction
local instance a45SplitFinishFifthRing : CommRing (FifthPivot c i) :=
  Ideal.Quotient.commRing (fifthPivotIdeal c i)
local instance a45SplitFinishFifthSelf : Module (FifthPivot c i) (FifthPivot c i) :=
  @Semiring.toModule (FifthPivot c i) (Ideal.Quotient.semiring (fifthPivotIdeal c i))
local instance a45SplitFinishFifthAction : DistribMulAction (FifthPivot c i) (FifthPivot c i) :=
  (a45SplitFinishFifthSelf c i).toDistribMulAction
local instance a45SplitFinishFourthOpenRing : CommRing (FourthNextOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fourthPivotQ c i)))
local instance a45SplitFinishFifthOpenRing : CommRing (FifthPreviousOpen c i) :=
  inferInstanceAs (CommRing (Localization.Away (fifthPivotP c i)))

private def nativeA5OldBase : OldVChart K →+* FifthPreviousOpen c i :=
  (a45Coeff5 c i).comp (w4OldNative c i)

private def nativeA5ReadFactor (j : W4ProjectiveRatio) :
    W4SingleFactor K →+* FifthPreviousOpen c i :=
  MvPolynomial.eval₂Hom (nativeA5OldBase c i) (fun _ => w4OldRatioOnA5 c i j)

private theorem nativeA5ReadFactor_C (j : W4ProjectiveRatio) (a : OldVChart K) :
    nativeA5ReadFactor c i j (MvPolynomial.C a) = nativeA5OldBase c i a := by
  simp only [nativeA5ReadFactor, MvPolynomial.eval₂Hom_C]
private theorem nativeA5ReadFactor_X (j : W4ProjectiveRatio) :
    nativeA5ReadFactor c i j (MvPolynomial.X ()) = w4OldRatioOnA5 c i j := by
  simp only [nativeA5ReadFactor, MvPolynomial.eval₂Hom_X']

def w4OldAmbientOnA5 : B4 K →+* FifthPreviousOpen c i :=
  w4OriginalProductLift K (nativeA5OldBase c i) (nativeA5ReadFactor c i)

private theorem a45_factor_readback (j : W4ProjectiveRatio) :
    ((actual_adjacent45_overlap c i).toRingHom.comp (w4OldAmbientOnA4 c i)).comp
      (w4OriginalFactor K j) = nativeA5ReadFactor c i j := by
  let F : B4 K →+* FourthNextOpen c i := w4OldAmbientOnA4 c i
  let G : FourthNextOpen c i →+* FifthPreviousOpen c i := (actual_adjacent45_overlap c i).toRingHom
  let H : W4SingleFactor K →+* B4 K := w4OriginalFactor K j
  change (G.comp F).comp H = nativeA5ReadFactor c i j
  apply MvPolynomial.ringHom_ext
  · intro a
    change G (F (H (MvPolynomial.C a))) = nativeA5ReadFactor c i j (MvPolynomial.C a)
    calc
      _ = G (F (w4ProductOldBase K a)) :=
        congrArg (fun z : B4 K => G (F z)) (w4OriginalFactor_C K j a)
      _ = G (a45Coeff4 c i (w4OldNative c i a)) :=
        congrArg (fun z : FourthNextOpen c i => G z) (w4A45AmbientOnA4_base c i a)
      _ = nativeA5OldBase c i a := (actual_adjacent45_scalars c i (w4OldNative c i a)).1
      _ = _ := (nativeA5ReadFactor_C c i j a).symm
  · rintro ⟨⟩
    change G (F (H (MvPolynomial.X ()))) = nativeA5ReadFactor c i j (MvPolynomial.X ())
    calc
      _ = G (F (bVar K (w4FactorLabel j))) :=
        congrArg (fun z : B4 K => G (F z)) (w4OriginalFactor_X K j)
      _ = G (w4A45AmbientRatio4 c i j) :=
        congrArg (fun z : FourthNextOpen c i => G z) (w4A45AmbientOnA4_ratio c i j)
      _ = w4OldRatioOnA5 c i j := w4A45AmbientRatio45 c i j
      _ = _ := (nativeA5ReadFactor_X c i j).symm

theorem w4OldAmbient_a45_commutes :
    (actual_adjacent45_overlap c i).toRingHom.comp (w4OldAmbientOnA4 c i) =
      w4OldAmbientOnA5 c i :=
  w4OriginalProductLift_unique K (nativeA5OldBase c i) (nativeA5ReadFactor c i)
    (nativeA5ReadFactor_C c i) ((actual_adjacent45_overlap c i).toRingHom.comp (w4OldAmbientOnA4 c i))
    (a45_factor_readback c i)

#print axioms w4OldAmbientOnA5
#print axioms w4OldAmbient_a45_commutes

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4NativeSpecialization
end
