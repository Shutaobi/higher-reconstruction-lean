import HigherReconstruction.DiagonalWalkNativeLowenDerivation31

/-! Typed transport and the original differential coefficient readback.
The only transports are proven equalities of integer degrees. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {r s n : ℤ} {x y : S}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

def nativeTermsRegrade31 (e : r=s) (f : TermsAt L r) : TermsAt L s :=
  fun w h => f w (by omega)

def nativeTermsTwist31 (t : ℤ) (f : TermsAt L r) : TermsAt L r :=
  fun w h => twist t (f w h)

theorem nativeTermsRegrade_multilinear31 (e : r=s) {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (nativeTermsRegrade31 e f) := by
  subst s
  exact hf

theorem nativeTermsDiff_regrade31 (e : r=s) (f : TermsAt L r) (w : Walk L x y)
    (h : w.deg+(s+1)=n) :
    nativeTermsDiff31 (nativeTermsRegrade31 e f) w h=nativeTermsDiff31 f w (by omega) := by
  subst s
  rfl

theorem nativeTermsDiff_read31 (f : TermsAt L r) (w : Walk L x y) (h : w.deg+r=n) :
    nativeTermsDiff31 f w (by omega : w.deg+(r+1)=n+1) =
      (L.hom x y).d n (f w h)-rhs f w (congrArg (·+1) h) := by
  have E : @Eq (TermsAt L r) (@rawCoeff31 k _ S L r (rawOfTerms31 f)) (@f) :=
    rawCoeff_rawOfTerms31 f
  change rawCoeff31 (rawDiff31 L r (rawOfTerms31 f)) w (by omega) = _
  rw [rawDiff31_read w h]
  exact congrArg₂ (·-·) (congrArg ((L.hom x y).d n)
    (congrArg (fun F : TermsAt L r => F w h) E)) (congrArg (fun F : TermsAt L r => rhs F w _) E)

theorem nativeTermsDiff_neg_eval31 (f : TermsAt L r) (w : Walk L x y) (h : w.deg+(r+1)=n) :
    nativeTermsDiff31 (nativeTermsNeg31 f) w h= -nativeTermsDiff31 f w h := by
  change rawCoeffEval31 w h (rawDiff31 L r (-rawOfTerms31 f)) =
    -rawCoeffEval31 w h (rawDiff31 L r (rawOfTerms31 f))
  rw [map_neg,map_neg]

theorem nativeTermsTwist_multilinear31 (t : ℤ) {f : TermsAt L r} (hf : Multilinear f) :
    Multilinear (nativeTermsTwist31 t f) := by
  by_cases h : t % 2 = 0
  · have e : @Eq (TermsAt L r) (@nativeTermsTwist31 k _ S L r t (@f)) (@f) := by
      funext x y n w e
      simp [nativeTermsTwist31,twist,h]
    rw [e]
    exact hf
  · have e : @Eq (TermsAt L r) (@nativeTermsTwist31 k _ S L r t (@f))
        (@nativeTermsNeg31 k _ S L r (@f)) := by
      funext x y n w e
      simp [nativeTermsTwist31,nativeTermsNeg31,twist,h]
    rw [e]
    exact nativeTermsNeg31_multilinear hf

theorem nativeTermsDiff_twist_eval31 (t : ℤ) (f : TermsAt L r) (w : Walk L x y)
    (h : w.deg+(r+1)=n) :
    nativeTermsDiff31 (nativeTermsTwist31 t f) w h=twist t (nativeTermsDiff31 f w h) := by
  by_cases ht : t % 2 = 0
  · have e : @Eq (TermsAt L r) (@nativeTermsTwist31 k _ S L r t (@f)) (@f) := by
      funext x y n w h
      simp [nativeTermsTwist31,twist,ht]
    rw [e]
    simp [twist,ht]
  · have e : @Eq (TermsAt L r) (@nativeTermsTwist31 k _ S L r t (@f))
        (@nativeTermsNeg31 k _ S L r (@f)) := by
      funext x y n w h
      simp [nativeTermsTwist31,nativeTermsNeg31,twist,ht]
    rw [e]
    simpa [twist,ht] using nativeTermsDiff_neg_eval31 f w h

#print axioms nativeTermsRegrade_multilinear31
#print axioms nativeTermsDiff_regrade31
#print axioms nativeTermsDiff_read31
#print axioms nativeTermsDiff_neg_eval31
#print axioms nativeTermsTwist_multilinear31
#print axioms nativeTermsDiff_twist_eval31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
