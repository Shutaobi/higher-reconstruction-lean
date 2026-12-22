import HROriginalKMMaximalPointLocalJetNaturality
import HROriginalKMRingAdicCompletionCompatibleJets

/-! At a maximal point the actual ring adic completion and the
completion of its localization agree.  Assemble the two explicit,
compatible families of local-jet isomorphisms in the actual pinned
completion type.  There is no new external formal completion input. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
universe u
variable {A : Type u} [CommRing A] (J : Ideal A) [J.IsMaximal]

local instance maximalAdicPoint_prime : J.IsPrime := (show J.IsMaximal from inferInstance).isPrime

abbrev MaximalPointLocalCompletion :=
  AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime J)) (Localization.AtPrime J)

private theorem maximalPointCompletionToLocal_compatible (x : AdicCompletion J A) :
    ∀ {m n}, ∀ h : m ≤ n, ringJetTransition (IsLocalRing.maximalIdeal (Localization.AtPrime J)) h
        (maximalPointLocalJetEquiv J n (AdicCompletion.evalₐ J n x)) =
      maximalPointLocalJetEquiv J m (AdicCompletion.evalₐ J m x) := by
  intro m n h
  change maximalPointLocalJetTransition J h
      (maximalPointLocalJetEquiv J n (AdicCompletion.evalₐ J n x)) =
    maximalPointLocalJetEquiv J m (AdicCompletion.evalₐ J m x)
  calc
    _ = maximalPointLocalJetEquiv J m
        (maximalPointAmbientJetTransition J h (AdicCompletion.evalₐ J n x)) :=
      DFunLike.congr_fun (maximalPointLocalJetEquiv_natural J h) (AdicCompletion.evalₐ J n x)
    _ = _ := congrArg (maximalPointLocalJetEquiv J m) (ringJetEval_compatible J h x)

private def maximalPointCompletionToLocal (x : AdicCompletion J A) : MaximalPointLocalCompletion J :=
  ringCompletionFromJets (IsLocalRing.maximalIdeal (Localization.AtPrime J))
    (fun n => maximalPointLocalJetEquiv J n (AdicCompletion.evalₐ J n x))
    (maximalPointCompletionToLocal_compatible J x)

private theorem maximalPointCompletionToLocal_read (x : AdicCompletion J A) (n : ℕ) :
    AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) n
      (maximalPointCompletionToLocal J x) =
      maximalPointLocalJetEquiv J n (AdicCompletion.evalₐ J n x) :=
  ringCompletionFromJets_read _ _ (maximalPointCompletionToLocal_compatible J x) n

private theorem maximalPointCompletionFromLocal_compatible (x : MaximalPointLocalCompletion J) :
    ∀ {m n}, ∀ h : m ≤ n, ringJetTransition J h ((maximalPointLocalJetEquiv J n).symm
        (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) n x)) =
      (maximalPointLocalJetEquiv J m).symm
        (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) m x) := by
  intro m n h
  let J' := IsLocalRing.maximalIdeal (Localization.AtPrime J)
  let y := AdicCompletion.evalₐ J' n x
  change maximalPointAmbientJetTransition J h ((maximalPointLocalJetEquiv J n).symm y) =
    (maximalPointLocalJetEquiv J m).symm (AdicCompletion.evalₐ J' m x)
  apply (maximalPointLocalJetEquiv J m).injective
  calc
    _ = maximalPointLocalJetTransition J h
        (maximalPointLocalJetEquiv J n ((maximalPointLocalJetEquiv J n).symm y)) :=
      (DFunLike.congr_fun (maximalPointLocalJetEquiv_natural J h)
        ((maximalPointLocalJetEquiv J n).symm y)).symm
    _ = maximalPointLocalJetTransition J h y := by rw [RingEquiv.apply_symm_apply]
    _ = AdicCompletion.evalₐ J' m x := ringJetEval_compatible J' h x
    _ = _ := ((maximalPointLocalJetEquiv J m).apply_symm_apply _).symm

private def maximalPointCompletionFromLocal (x : MaximalPointLocalCompletion J) : AdicCompletion J A :=
  ringCompletionFromJets J
    (fun n => (maximalPointLocalJetEquiv J n).symm
      (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) n x))
    (maximalPointCompletionFromLocal_compatible J x)

private theorem maximalPointCompletionFromLocal_read (x : MaximalPointLocalCompletion J) (n : ℕ) :
    AdicCompletion.evalₐ J n (maximalPointCompletionFromLocal J x) =
      (maximalPointLocalJetEquiv J n).symm
        (AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) n x) :=
  ringCompletionFromJets_read _ _ (maximalPointCompletionFromLocal_compatible J x) n

def maximalPointAdicCompletionEquiv : AdicCompletion J A ≃+* MaximalPointLocalCompletion J where
  toFun := maximalPointCompletionToLocal J
  invFun := maximalPointCompletionFromLocal J
  left_inv x := by
    apply ringJetEval_ext J
    intro n
    rw [maximalPointCompletionFromLocal_read, maximalPointCompletionToLocal_read,
      RingEquiv.symm_apply_apply]
  right_inv x := by
    apply ringJetEval_ext (IsLocalRing.maximalIdeal (Localization.AtPrime J))
    intro n
    rw [maximalPointCompletionToLocal_read, maximalPointCompletionFromLocal_read,
      RingEquiv.apply_symm_apply]
  map_mul' x y := by
    apply ringJetEval_ext (IsLocalRing.maximalIdeal (Localization.AtPrime J))
    intro n
    simp only [maximalPointCompletionToLocal_read, map_mul]
  map_add' x y := by
    apply ringJetEval_ext (IsLocalRing.maximalIdeal (Localization.AtPrime J))
    intro n
    simp only [maximalPointCompletionToLocal_read, map_add]

theorem maximalPointAdicCompletionEquiv_read (a : A) :
    maximalPointAdicCompletionEquiv J (algebraMap A (AdicCompletion J A) a) =
      algebraMap (Localization.AtPrime J) (MaximalPointLocalCompletion J)
        (algebraMap A (Localization.AtPrime J) a) := by
  apply ringJetEval_ext (IsLocalRing.maximalIdeal (Localization.AtPrime J))
  intro n
  change AdicCompletion.evalₐ (IsLocalRing.maximalIdeal (Localization.AtPrime J)) n
    (maximalPointCompletionToLocal J (algebraMap A (AdicCompletion J A) a)) = _
  rw [maximalPointCompletionToLocal_read,
    (AdicCompletion.evalₐ J n).commutes, (AdicCompletion.evalₐ _ n).commutes]
  exact maximalPointLocalJetEquiv_read J n a

#print axioms maximalPointAdicCompletionEquiv
#print axioms maximalPointAdicCompletionEquiv_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
