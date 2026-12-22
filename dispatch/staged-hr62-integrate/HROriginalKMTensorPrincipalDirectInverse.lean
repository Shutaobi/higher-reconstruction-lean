import HROriginalKMTensorPrincipalDirectLifts

/-! The two actual universal-property maps are inverse.  The only
tests are the tensor generators and the ring-localization generators. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect

open HROriginalKMTensorUniversalTools
universe u
variable {R S E F L U : Type u}
variable [CommRing R] [CommRing S] [CommRing E] [CommRing F] [CommRing L] [CommRing U]
variable [Algebra R S] [Algebra R E] [Algebra R F] [Algebra E L] [Algebra (S ⊗[R] E) U]
variable (P : Data R S E F L U)

private theorem Data.toFromNewLocalization :
    P.toNewLocalization.comp P.fromNewLocalization = RingHom.id U := by
  letI := P.newLoc
  apply IsLocalization.ringHom_ext (Submonoid.powers (tensorRightRing R S E P.d))
  apply tensorRingHom_ext R S E
  · apply RingHom.ext
    intro s
    change P.toNewLocalization (P.fromNewLocalization
      (algebraMap (S ⊗[R] E) U (tensorLeftRing R S E s))) =
      algebraMap (S ⊗[R] E) U (tensorLeftRing R S E s)
    rw [P.fromNewLocalization_reads, Data.onWhole, baseChangeRingMap_left, P.toNewLocalization_left]
  · apply RingHom.ext
    intro x
    change P.toNewLocalization (P.fromNewLocalization
      (algebraMap (S ⊗[R] E) U (tensorRightRing R S E x))) =
      algebraMap (S ⊗[R] E) U (tensorRightRing R S E x)
    rw [P.fromNewLocalization_reads, Data.onWhole, baseChangeRingMap_right,
      P.toNewLocalization_right, P.actualOldOpenToNew_reads]

private theorem Data.fromToNewLocalization_right :
    ((P.fromNewLocalization.comp P.toNewLocalization).comp (tensorRightRing R S F)).comp P.e.toRingHom =
      (tensorRightRing R S F).comp P.e.toRingHom := by
  letI := P.origLoc
  apply IsLocalization.ringHom_ext (Submonoid.powers P.d)
  apply RingHom.ext
  intro x
  change P.fromNewLocalization (P.toNewLocalization
      (tensorRightRing R S F (P.e (algebraMap E L x)))) =
    tensorRightRing R S F (P.e (algebraMap E L x))
  have h : P.e (algebraMap E L x) = P.b x := DFunLike.congr_fun P.reads x
  rw [h, P.toNewLocalization_right, P.actualOldOpenToNew_reads,
    P.fromNewLocalization_reads, Data.onWhole, baseChangeRingMap_right]

private theorem Data.fromToNewLocalization :
    P.fromNewLocalization.comp P.toNewLocalization = RingHom.id (S ⊗[R] F) := by
  apply tensorRingHom_ext R S F
  · apply RingHom.ext
    intro s
    change P.fromNewLocalization (P.toNewLocalization (tensorLeftRing R S F s)) = tensorLeftRing R S F s
    rw [P.toNewLocalization_left, P.fromNewLocalization_reads, Data.onWhole, baseChangeRingMap_left]
  · apply RingHom.ext
    intro x
    obtain ⟨y, hy⟩ := P.e.surjective x
    rw [← hy]
    exact DFunLike.congr_fun P.fromToNewLocalization_right y

def Data.actualTensorEquiv : U ≃+* S ⊗[R] F :=
  RingEquiv.ofRingHom P.fromNewLocalization P.toNewLocalization P.fromToNewLocalization P.toFromNewLocalization

theorem Data.actualTensorEquiv_reads (x : S ⊗[R] E) :
    P.actualTensorEquiv (algebraMap (S ⊗[R] E) U x) = P.onWhole x :=
  P.fromNewLocalization_reads x

#print axioms Data.actualTensorEquiv
#print axioms Data.actualTensorEquiv_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect
