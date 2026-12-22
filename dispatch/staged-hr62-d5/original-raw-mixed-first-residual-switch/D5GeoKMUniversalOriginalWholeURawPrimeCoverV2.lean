import D5GeoKMUniversalOriginalWholeURawNormalization
import D5GeoKMUniversalOriginalWholeUPuVDensity
import D5GeoKMUniversalOriginalRawFrameAffineClosureUniversal
import D5GeoKMUniversalOriginalRawWholeFramesFirstRatioCut

/-! On *every whole original raw u frame* the literal V and P_u
readings generate the unit ideal. It follows that the two exact
principal opens cover every prime and remain a cover after arbitrary
base change, before any denominator is inverted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open AlgebraicGeometry W4Universal
universe u v
variable (K : Type u) [Field K] [CharZero K]

local instance rawWholeUCoverSourceCommRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawWholeUCoverTargetCommRing (f : Fin 4 → Bool) : CommRing (OriginalRawFrameClosureRing K false f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K false f))

def originalWholeRawUCoverOldCoeff (f : Fin 4 → Bool) : OldUChart K →+* OriginalRawFrameClosureRing K false f :=
  (originalWholeURawNormalizedCutEquiv K f).symm.toRingHom.comp
    ((ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f)).comp MvPolynomial.C)

private theorem originalWholeRawUCoverOldCoeff_read (f : Fin 4 → Bool) (a : FirstUProduct K) :
    originalWholeRawUCoverOldCoeff K f (firstURawToChart K a) =
      ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a) := by
  apply (originalWholeURawNormalizedCutEquiv K f).injective
  change originalWholeURawNormalizedCutEquiv K f ((originalWholeURawNormalizedCutEquiv K f).symm
      (ActualGraphCut.cutRead (originalWholeUNormalizedGraphRead K f) (MvPolynomial.C (firstURawToChart K a)))) =
    originalWholeURawNormalizedCutEquiv K f (ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (MvPolynomial.C a))
  rw [RingEquiv.apply_symm_apply, originalWholeURawNormalizedCutEquiv_C]

def originalWholeRawU_V (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K false f :=
  ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (originalRawWholeFirstRatio K)

def originalWholeRawU_Pu (f : Fin 4 → Bool) : OriginalRawFrameClosureRing K false f :=
  ActualGraphCut.cutRead (firstOriginalUFrameCommon_read K f) (firstURawWholePuDen K)

theorem originalWholeRawU_V_reads_old (f : Fin 4 → Bool) :
    originalWholeRawUCoverOldCoeff K f (oldUCoeff K (oldUV K)) = originalWholeRawU_V K f := by
  have h := originalWholeRawUCoverOldCoeff_read K f (MvPolynomial.C (oldUV K))
  rw [firstURawToChart_C] at h
  exact h

theorem originalWholeRawU_Pu_reads_old (f : Fin 4 → Bool) :
    originalWholeRawUCoverOldCoeff K f (oldUCoeff K (oldUPu K)) = originalWholeRawU_Pu K f := by
  have h := originalWholeRawUCoverOldCoeff_read K f (MvPolynomial.C (oldUPu K))
  rw [firstURawToChart_C] at h
  exact h

theorem originalWholeRawU_V_Pu_unitIdeal {A : Type v} [CommRing A] (f : Fin 4 → Bool)
    (g : OriginalRawFrameClosureRing K false f →+* A) :
    Ideal.span ({g (originalWholeRawU_V K f), g (originalWholeRawU_Pu K f)} : Set A) = ⊤ := by
  have h := oldU_original_V_Pu_unitIdeal K (g.comp (originalWholeRawUCoverOldCoeff K f))
  simpa only [RingHom.comp_apply, originalWholeRawU_V_reads_old, originalWholeRawU_Pu_reads_old] using h

theorem originalWholeRawU_V_Pu_primeCover {A : Type v} [CommRing A] (f : Fin 4 → Bool)
    (g : OriginalRawFrameClosureRing K false f →+* A) (q : PrimeSpectrum A) :
    q ∈ PrimeSpectrum.basicOpen (g (originalWholeRawU_V K f)) ∨
      q ∈ PrimeSpectrum.basicOpen (g (originalWholeRawU_Pu K f)) := by
  let a := g (originalWholeRawU_V K f)
  let b := g (originalWholeRawU_Pu K f)
  have hab : IsCoprime a b := by
    apply (Ideal.sup_eq_top_iff_isCoprime a b).mp
    rw [← Ideal.span_insert]
    exact originalWholeRawU_V_Pu_unitIdeal K f g
  by_cases ha : a ∈ q.asIdeal
  · right
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    intro hb
    obtain ⟨x, y, hxy⟩ := hab
    have h₁ : (1 : A) ∈ q.asIdeal := by
      rw [← hxy]
      exact q.asIdeal.add_mem (q.asIdeal.mul_mem_left x ha) (q.asIdeal.mul_mem_left y hb)
    have ht : (⊤ : Ideal A) ≤ q.asIdeal := by
      intro z _
      simpa only [mul_one] using q.asIdeal.mul_mem_left z h₁
    exact q.isPrime.ne_top (le_antisymm le_top ht)
  · exact Or.inl ((PrimeSpectrum.mem_basicOpen _ _).mpr ha)

#print axioms originalWholeRawU_V_reads_old
#print axioms originalWholeRawU_Pu_reads_old
#print axioms originalWholeRawU_V_Pu_unitIdeal
#print axioms originalWholeRawU_V_Pu_primeCover

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
