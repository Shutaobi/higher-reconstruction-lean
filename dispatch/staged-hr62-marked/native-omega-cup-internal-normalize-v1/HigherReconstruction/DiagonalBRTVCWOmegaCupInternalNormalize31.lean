import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalRebase31
import HigherReconstruction.DiagonalBRTVCWOmegaCupRowInternalLeibniz31

/-! Normalize actual adjacent bounded rows to the same cochain
indices as the verified signed tensor-cut Leibniz equation.
The source cochain degree is unchanged, and the new target is
literally the successor of the old original target. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move postD preCast post_idx pre_idx internalStage)
open BoundedOmegaDifferential (omegaD)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem idxNext31 (q : ℤ) (p t : ℕ) (i : ℤ) : idx q p t (i+1) = idx q p t i + 1 :=
  (pre_idx q p t i).trans (post_idx q p t i).symm

def cupMovedNext31 (q : ℤ) (p t : ℕ) (a : Carrier k A B t q) (i : ℤ) :
    RowAt k (A.term (i+1)) (B.term (idx q p t i+1)) p t :=
  (move k B t (idxNext31 q p t i)).comp (a p (i+1))

theorem cupRowInternal_actual31 (q : ℤ) (p t : ℕ) (a : Carrier k A B t q) (i : ℤ) :
    (move k B t (post_idx q p t i).symm).comp (internalStage k q t a p i) =
      cupRowInternal31 k q (A.cochain.d i) (B.cochain.d (idx q p t i))
        (a p i) (cupMovedNext31 k q p t a i) := by
  apply LinearMap.ext
  intro x
  change move k B t (post_idx q p t i).symm (internalStage k q t a p i x) =
    omegaD k B t (idx q p t i) (a p i x) -
      BoundedInternal.internalSign k q p •
        move k B t (idxNext31 q p t i)
          (a p (i+1) (BoundedSourceTensor.sourceD k A p i x))
  exact internalStage_uncast_apply31 k q p t a i x

theorem cupInternalOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx s m uₒ (idx r p t i) + 1 = idx ((r+s)+1) (p+m) (t+uₒ) i :=
  (congrArg (fun j : ℤ => j+1) (cupIdx31 r s p m t uₒ i)).trans
    (post_idx (r+s) (p+m) (t+uₒ) i)

theorem cupInternalRightOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx (r+(s+1)) (p+m) (t+uₒ) i = idx s m uₒ (idx r p t i) + 1 :=
  (cupIdx31 r (s+1) p m t uₒ i).symm.trans (post_idx s m uₒ (idx r p t i)).symm

theorem cupInternalLeftOut31 (r s : ℤ) (p m t uₒ : ℕ) (i : ℤ) :
    idx ((r+1)+s) (p+m) (t+uₒ) i = idx s m uₒ (idx r p t i) + 1 :=
  ((cupIdx31 (r+1) s p m t uₒ i).symm.trans
    (congrArg (idx s m uₒ) (post_idx r p t i).symm)).trans
      (idxNext31 s m uₒ (idx r p t i))

#print axioms cupMovedNext31
#print axioms cupRowInternal_actual31
#print axioms cupInternalOut31
#print axioms cupInternalRightOut31
#print axioms cupInternalLeftOut31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
