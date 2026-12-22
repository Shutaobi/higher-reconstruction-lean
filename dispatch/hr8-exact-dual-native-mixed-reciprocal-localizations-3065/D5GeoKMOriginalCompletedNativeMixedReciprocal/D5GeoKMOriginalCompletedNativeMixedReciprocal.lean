import D5GeoKMOriginalCompletedNativeMixedPuPvMarks
import D5GeoKMNamedAssociatedLocalizationEquiv

/-! Literal mixed first overlap of the original completed old V and U
sides. It is formed by first entering their native reciprocal ratio
opens and then inverting the exact associated Pv/Pu marks. Both
directions read the same completed coefficients and the literal ratio
or its inverse. No equivalence on the whole sixth chart is claimed. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open HigherReconstruction.D5Contact.Formal.Geometry
open NamedPrincipalBaseChange
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance nativeMixedOrderedUAction :
    DistribMulAction (ActualUCompletedChart c i) (ActualUCompletedChart c i) :=
  (@Semiring.toModule (ActualUCompletedChart c i)
    (Ideal.Quotient.semiring (relations (actual c i).rev))).toDistribMulAction
local instance nativeMixedOrderedVAction :
    DistribMulAction (KMOverlap.VChart c i) (KMOverlap.VChart c i) :=
  (@Semiring.toModule (KMOverlap.VChart c i)
    (Ideal.Quotient.semiring (relations (actual c i)))).toDistribMulAction

def actualCompletedVOverlapPv : Overlap (actual c i) :=
  actualCompletedVNativeOverlapRead c i (headPv c i)
def actualCompletedUOverlapPu : Overlap (actual c i).rev :=
  actualCompletedUNativeOverlapRead c i (actualUCompletedPu c i)

abbrev ActualCompletedVNativeMixed := Localization.Away (actualCompletedVOverlapPv c i)
abbrev ActualCompletedUNativeMixed := Localization.Away (actualCompletedUOverlapPu c i)

def actualCompletedVNativeMixedRead : Overlap (actual c i) →+* ActualCompletedVNativeMixed c i :=
  algebraMap _ _
def actualCompletedUNativeMixedRead : Overlap (actual c i).rev →+* ActualCompletedUNativeMixed c i :=
  algebraMap _ _

def actualCompletedNativeMixedReciprocal :
    ActualCompletedVNativeMixed c i ≃+* ActualCompletedUNativeMixed c i :=
  associatedAwayAcross (actualOverlap c i) (actualCompletedVOverlapPv c i) (actualCompletedUOverlapPu c i)
    (actualCompletedNativeOverlap_Pv_associated_Pu c i)

theorem actualCompletedNativeMixedReciprocal_forward (a : Overlap (actual c i)) :
    actualCompletedNativeMixedReciprocal c i (actualCompletedVNativeMixedRead c i a) =
      actualCompletedUNativeMixedRead c i (actualOverlap c i a) :=
  associatedAwayAcross_read (actualOverlap c i) _ _ (actualCompletedNativeOverlap_Pv_associated_Pu c i) a

theorem actualCompletedNativeMixedReciprocal_reverse (a : Overlap (actual c i).rev) :
    (actualCompletedNativeMixedReciprocal c i).symm (actualCompletedUNativeMixedRead c i a) =
      actualCompletedVNativeMixedRead c i ((actualOverlap c i).symm a) :=
  associatedAwayAcross_reverse_read (actualOverlap c i) _ _
    (actualCompletedNativeOverlap_Pv_associated_Pu c i) a

theorem actualCompletedNativeMixedReciprocal_forward_base (a : Local.BaseRing c) :
    actualCompletedNativeMixedReciprocal c i
      (actualCompletedVNativeMixedRead c i (coeff (actual c i) a)) =
        actualCompletedUNativeMixedRead c i (coeff (actual c i).rev a) := by
  rw [actualCompletedNativeMixedReciprocal_forward, actualOverlap_coeff]

theorem actualCompletedNativeMixedReciprocal_reverse_base (a : Local.BaseRing c) :
    (actualCompletedNativeMixedReciprocal c i).symm
      (actualCompletedUNativeMixedRead c i (coeff (actual c i).rev a)) =
        actualCompletedVNativeMixedRead c i (coeff (actual c i) a) := by
  rw [← actualCompletedNativeMixedReciprocal_forward_base c i a, RingEquiv.symm_apply_apply]

theorem actualCompletedNativeMixedReciprocal_forward_ratio :
    actualCompletedNativeMixedReciprocal c i (actualCompletedVNativeMixedRead c i (gen (actual c i))) =
      actualCompletedUNativeMixedRead c i (recipGen (actual c i).rev) := by
  rw [actualCompletedNativeMixedReciprocal_forward, actualOverlap_gen]

theorem actualCompletedNativeMixedReciprocal_reverse_ratio :
    (actualCompletedNativeMixedReciprocal c i).symm (actualCompletedUNativeMixedRead c i (gen (actual c i).rev)) =
      actualCompletedVNativeMixedRead c i (recipGen (actual c i)) := by
  rw [actualCompletedNativeMixedReciprocal_reverse]
  have he : (actualOverlap c i).symm (gen (actual c i).rev) = recipGen (actual c i) :=
    (RingEquiv.symm_apply_eq _).2 (overlapToOther_recip (actual c i)).symm
  rw [he]

#print axioms actualCompletedNativeMixedReciprocal_forward
#print axioms actualCompletedNativeMixedReciprocal_reverse
#print axioms actualCompletedNativeMixedReciprocal_forward_base
#print axioms actualCompletedNativeMixedReciprocal_reverse_base
#print axioms actualCompletedNativeMixedReciprocal_forward_ratio
#print axioms actualCompletedNativeMixedReciprocal_reverse_ratio
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
