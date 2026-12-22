import HROriginalKMTensorPrincipalDirectArrows

/-! Exact map from the tensor of the actual old principal open to
the principal open in the changed chart.  Categorical tensor pushout
generates it with both maps prescribed. -/

open scoped TensorProduct
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect

open HROriginalKMTensorUniversalTools
universe u
variable {R S E F L U : Type u}
variable [CommRing R] [CommRing S] [CommRing E] [CommRing F] [CommRing L] [CommRing U]
variable [Algebra R S] [Algebra R E] [Algebra R F] [Algebra E L] [Algebra (S ⊗[R] E) U]
variable (P : Data R S E F L U)

def Data.actualOldOpenToNew : F →+* U := P.oldLocToNew.comp P.e.symm.toRingHom

theorem Data.actualOldOpenToNew_reads (x : E) :
    P.actualOldOpenToNew (P.b x) = algebraMap (S ⊗[R] E) U (tensorRightRing R S E x) := by
  have h : P.e (algebraMap E L x) = P.b x := DFunLike.congr_fun P.reads x
  change P.oldLocToNew (P.e.symm (P.b x)) = _
  rw [← h, RingEquiv.symm_apply_apply, P.oldLocToNew_reads]

theorem Data.liftScalarsAgree :
    ((algebraMap (S ⊗[R] E) U).comp (tensorLeftRing R S E)).comp (algebraMap R S) =
      P.actualOldOpenToNew.comp (algebraMap R F) := by
  apply RingHom.ext
  intro a
  have h : P.b (algebraMap R E a) = algebraMap R F a := DFunLike.congr_fun P.bOver a
  change algebraMap (S ⊗[R] E) U (tensorLeftRing R S E (algebraMap R S a)) =
    P.actualOldOpenToNew (algebraMap R F a)
  rw [← h, P.actualOldOpenToNew_reads]
  exact congrArg (algebraMap (S ⊗[R] E) U) (DFunLike.congr_fun (tensorRing_same_scalar R S E) a)

def Data.toNewLocalization : S ⊗[R] F →+* U :=
  tensorRingLift R S F ((algebraMap (S ⊗[R] E) U).comp (tensorLeftRing R S E))
    P.actualOldOpenToNew P.liftScalarsAgree

theorem Data.toNewLocalization_left (s : S) :
    P.toNewLocalization (tensorLeftRing R S F s) =
      algebraMap (S ⊗[R] E) U (tensorLeftRing R S E s) :=
  DFunLike.congr_fun (tensorRingLift_left R S F _ P.actualOldOpenToNew P.liftScalarsAgree) s

theorem Data.toNewLocalization_right (x : F) :
    P.toNewLocalization (tensorRightRing R S F x) = P.actualOldOpenToNew x :=
  DFunLike.congr_fun (tensorRingLift_right R S F _ P.actualOldOpenToNew P.liftScalarsAgree) x

#print axioms Data.actualOldOpenToNew_reads
#print axioms Data.liftScalarsAgree
#print axioms Data.toNewLocalization_left
#print axioms Data.toNewLocalization_right

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTensorPrincipalDirect
