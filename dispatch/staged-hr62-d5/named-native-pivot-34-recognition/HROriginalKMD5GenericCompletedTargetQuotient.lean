import HROriginalKMD5GenericAmbientCompletedMarked
import HROriginalKMD5GenericLocalQuotientRead

/-! Exact completion of the real local quotient. The named standard
input is Stacks [00MA](2),(3), applied to ker(f) → A → B. Since f maps
the maximal ideal onto that of B, the quotient filtration is exactly
the m_B filtration, not an unrelated completion. Use the natural
quotient map furnished by this sequence (with its original reads). -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u

def NoetherianLocalCompletionQuotient_00MA : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B),
    IsNoetherianRing A → Function.Surjective f →
    Ideal.map f (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal B →
    ∃ (e : (AdicCompletion (IsLocalRing.maximalIdeal A) A ⧸
          Ideal.map (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A))
            (RingHom.ker f)) ≃+* AdicCompletion (IsLocalRing.maximalIdeal B) B),
      ∀ x : A, e (Ideal.Quotient.mk _
        (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A) x)) =
          algebraMap B (AdicCompletion (IsLocalRing.maximalIdeal B) B) (f x)

variable {K : Type u} [Field K] [CharZero K] (c : K)

abbrev OriginalD5TargetGenericCompleted :=
  AdicCompletion (IsLocalRing.maximalIdeal (OriginalD5TargetGenericLocal c))
    (OriginalD5TargetGenericLocal c)

def originalD5GenericCompletedEquationIdeal : Ideal (OriginalD5AmbientGenericCompleted c) :=
  Ideal.map (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c))
    (originalD5LocalizedEquationIdeal c)

/-- Completion of the literal target localization is the quotient
of the literal ambient completion by the image of the original equation. -/
theorem actualD5GenericCompletedTargetQuotient
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u}) :
    ∃ (e : (OriginalD5AmbientGenericCompleted c ⧸ originalD5GenericCompletedEquationIdeal c)
        ≃+* OriginalD5TargetGenericCompleted c),
      ∀ x : OriginalD5AmbientGenericLocal c,
        e (Ideal.Quotient.mk (originalD5GenericCompletedEquationIdeal c)
          (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c) x)) =
        algebraMap (OriginalD5TargetGenericLocal c) (OriginalD5TargetGenericCompleted c)
          (actualD5GenericLocalQuotientRead c x) := by
  obtain ⟨e, he⟩ := quotientComplete (OriginalD5AmbientGenericLocal c)
    (OriginalD5TargetGenericLocal c) (actualD5GenericLocalQuotientRead c)
    (originalD5AmbientGenericLocal_regular_dimension c disk).1
    (actualD5GenericLocalQuotientRead_surjective c) (actualD5GenericLocalQuotientRead_map_maximal c)
  have hk : Ideal.map
      (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c))
      (RingHom.ker (actualD5GenericLocalQuotientRead c)) = originalD5GenericCompletedEquationIdeal c :=
    congrArg (Ideal.map
      (algebraMap (OriginalD5AmbientGenericLocal c) (OriginalD5AmbientGenericCompleted c)))
      (actualD5GenericLocalQuotientRead_ker c)
  refine ⟨(Ideal.quotEquivOfEq hk.symm).trans e, ?_⟩
  intro x
  exact he x

#print axioms actualD5GenericCompletedTargetQuotient
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
