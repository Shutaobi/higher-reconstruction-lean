import D5ActualAffineMomentCoordinateInverse
import D5ActualOriginalKMExtendedMoment
import Mathlib.Tactic.NormNum

/-! On the actual original Cartan polynomial ring, the ordered finite
CBH simple coefficients give a ring equivalence with explicit inverse.
The extending parameter is handled by the trace equation, not by a
new independent polynomial generator. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase Weyl
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalKMParameterHalf : OriginalParameters K := MvPolynomial.C (1/2 : K)

private theorem originalKMParameterHalf_add :
    originalKMParameterHalf K + originalKMParameterHalf K = 1 := by
  change MvPolynomial.C (1/2 : K) + MvPolynomial.C (1/2 : K) = 1
  rw [← map_add, show (1/2 : K) + 1/2 = 1 by norm_num, map_one]

def originalKMFiniteMomentForward : OriginalParameters K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (Weyl.momentE MvPolynomial.X)

def originalKMFiniteMomentInverse : OriginalParameters K →+* OriginalParameters K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (actualD5SimpleMomentInverse (originalKMParameterHalf K) MvPolynomial.X)

omit [CharZero K] in
private theorem originalKMFiniteMomentForward_X (j : Fin 5) :
    originalKMFiniteMomentForward K (MvPolynomial.X j) = Weyl.momentE MvPolynomial.X j :=
  MvPolynomial.eval₂Hom_X' _ _ _

omit [CharZero K] in
private theorem originalKMFiniteMomentInverse_X (j : Fin 5) :
    originalKMFiniteMomentInverse K (MvPolynomial.X j) =
      actualD5SimpleMomentInverse (originalKMParameterHalf K) MvPolynomial.X j :=
  MvPolynomial.eval₂Hom_X' _ _ _

omit [CharZero K] in
theorem originalKMFiniteMomentForward_reads_original (j : Fin 5) :
    originalKMFiniteMomentForward K (MvPolynomial.X j) = originalKMExtendedMoment K (some j) :=
  originalKMFiniteMomentForward_X K j

private theorem originalKMFiniteMoment_left :
    (originalKMFiniteMomentInverse K).comp (originalKMFiniteMomentForward K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [originalKMFiniteMomentInverse, originalKMFiniteMomentForward]
  · intro j
    rw [RingHom.comp_apply, originalKMFiniteMomentForward_X, RingHom.id_apply]
    have hf : originalKMFiniteMomentInverse K ∘ MvPolynomial.X =
        actualD5SimpleMomentInverse (originalKMParameterHalf K) MvPolynomial.X :=
      funext (originalKMFiniteMomentInverse_X K)
    have aux := map_moment (originalKMFiniteMomentInverse K) (MvPolynomial.X : Weyl.Vec (OriginalParameters K))
    rw [hf] at aux
    exact (congrFun aux j).trans
      (congrFun (actualD5Moment_after_simpleMomentInverse _ (originalKMParameterHalf_add K) MvPolynomial.X) j)

private theorem originalKMFiniteMoment_right :
    (originalKMFiniteMomentForward K).comp (originalKMFiniteMomentInverse K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [originalKMFiniteMomentForward, originalKMFiniteMomentInverse]
  · intro j
    rw [RingHom.comp_apply, originalKMFiniteMomentInverse_X, RingHom.id_apply]
    have hf : originalKMFiniteMomentForward K ∘ MvPolynomial.X = Weyl.momentE MvPolynomial.X :=
      funext (originalKMFiniteMomentForward_X K)
    have hh : originalKMFiniteMomentForward K (originalKMParameterHalf K) = originalKMParameterHalf K :=
      MvPolynomial.eval₂Hom_C _ _ _
    have aux := actualD5SimpleMomentInverse_map (originalKMFiniteMomentForward K)
      (originalKMParameterHalf K) (MvPolynomial.X : Weyl.Vec (OriginalParameters K))
    rw [hf, hh] at aux
    exact (congrFun aux j).trans
      (congrFun (actualD5SimpleMomentInverse_after_moment _ (originalKMParameterHalf_add K) MvPolynomial.X) j)

def originalKMFiniteMomentEquiv : OriginalParameters K ≃+* OriginalParameters K :=
  RingEquiv.ofBijective (originalKMFiniteMomentForward K) ⟨
    (show Function.LeftInverse (originalKMFiniteMomentInverse K) (originalKMFiniteMomentForward K) from
      fun x => DFunLike.congr_fun (originalKMFiniteMoment_left K) x).injective,
    (show Function.RightInverse (originalKMFiniteMomentInverse K) (originalKMFiniteMomentForward K) from
      fun x => DFunLike.congr_fun (originalKMFiniteMoment_right K) x).surjective⟩

theorem originalKMFiniteMomentEquiv_reads (j : Fin 5) :
    originalKMFiniteMomentEquiv K (MvPolynomial.X j) = originalKMExtendedMoment K (some j) :=
  originalKMFiniteMomentForward_reads_original K j

#print axioms originalKMFiniteMoment_left
#print axioms originalKMFiniteMoment_right
#print axioms originalKMFiniteMomentEquiv_reads
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
