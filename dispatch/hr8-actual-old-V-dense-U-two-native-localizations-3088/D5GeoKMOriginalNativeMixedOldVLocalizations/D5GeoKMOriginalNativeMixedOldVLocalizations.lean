import D5GeoKMOriginalCompletedNativeMixedOrderedProjections
import D5GeoKMNamedPrincipalLocalizationMatching
import D5GeoKMUniversalSixthActualOldVDoubleOverlapBase

/-! Literal old V source localizations into the native completed V
principal charts, reading the original Pv then the original U. These
are the two ordered base-change squares for the true OldVDenseU ring
already used by the six-atlas, not newly chosen isomorphic inputs. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal W4NativeSpecialization NamedPrincipalBaseChange
open HigherReconstruction.D5Contact.Formal.Geometry
universe u
variable {K : Type u} [Field K]
variable (c : K) (i : {z : K // z ^ 2 = -1})

local instance originalMixedOldVNativeAction :
    DistribMulAction (KMOverlap.VChart c i) (KMOverlap.VChart c i) :=
  (@Semiring.toModule (KMOverlap.VChart c i)
    (Ideal.Quotient.semiring (relations (actual c i)))).toDistribMulAction

theorem w4OldNative_read_Pv : w4OldNative c i (oldVProduct K) = headPv c i := by
  change w4OldNative c i (oldVCoeff K (vProduct K)) = _
  rw [w4OldNative_C, w4CartanNative_prod]

theorem w4OldNative_read_U :
    w4OldNative c i (oldVCoeff K (MvPolynomial.X none)) = coord (actual c i) := by
  rw [w4OldNative_C, w4CartanNative, MvPolynomial.eval₂Hom_X']
  rfl

def originalOldVDenseNativeRead : OldVDense K →+* ActualVNativeByPv c i :=
  localizeToMatching (w4OldNative c i) (oldVProduct K) (headPv c i) (w4OldNative_read_Pv c i)

theorem originalOldVDenseNativeRead_onOld (a : OldVChart K) :
    originalOldVDenseNativeRead c i (oldVOpen K a) =
      algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (w4OldNative c i a) :=
  localizeToMatching_read (w4OldNative c i) (oldVProduct K) (headPv c i) (w4OldNative_read_Pv c i) a

theorem originalOldVDenseNativeRead_U :
    originalOldVDenseNativeRead c i (gCoeff K (MvPolynomial.X none)) =
      algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (coord (actual c i)) := by
  change originalOldVDenseNativeRead c i (oldVOpen K (oldVCoeff K (MvPolynomial.X none))) = _
  rw [originalOldVDenseNativeRead_onOld, w4OldNative_read_U]

def originalOldVDenseUNativeOrderedRead : OldVDenseU K →+* ActualVNativeMixedByRatio c i :=
  localizeToMatching (originalOldVDenseNativeRead c i) (gCoeff K (MvPolynomial.X none))
    (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (coord (actual c i)))
    (originalOldVDenseNativeRead_U c i)

theorem originalOldVDenseUNativeOrderedRead_onDense (a : OldVDense K) :
    originalOldVDenseUNativeOrderedRead c i (exactOldVDenseURead K a) =
      algebraMap (ActualVNativeByPv c i) (ActualVNativeMixedByRatio c i) (originalOldVDenseNativeRead c i a) :=
  localizeToMatching_read (originalOldVDenseNativeRead c i) (gCoeff K (MvPolynomial.X none))
    (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (coord (actual c i)))
    (originalOldVDenseNativeRead_U c i) a

theorem originalOldVDenseNative_isPushout :
    IsPushout (CommRingCat.ofHom (oldVOpen K)) (CommRingCat.ofHom (w4OldNative c i))
      (CommRingCat.ofHom (originalOldVDenseNativeRead c i))
      (CommRingCat.ofHom (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i))) :=
  localizeToMatching_isPushout (w4OldNative c i) (oldVProduct K) (headPv c i) (w4OldNative_read_Pv c i)

theorem originalOldVDenseUNativeOrdered_isPushout :
    IsPushout (CommRingCat.ofHom (exactOldVDenseURead K)) (CommRingCat.ofHom (originalOldVDenseNativeRead c i))
      (CommRingCat.ofHom (originalOldVDenseUNativeOrderedRead c i))
      (CommRingCat.ofHom (algebraMap (ActualVNativeByPv c i) (ActualVNativeMixedByRatio c i))) :=
  localizeToMatching_isPushout (originalOldVDenseNativeRead c i) (gCoeff K (MvPolynomial.X none))
    (algebraMap (KMOverlap.VChart c i) (ActualVNativeByPv c i) (coord (actual c i)))
    (originalOldVDenseNativeRead_U c i)

#print axioms w4OldNative_read_Pv
#print axioms w4OldNative_read_U
#print axioms originalOldVDenseUNativeOrderedRead_onDense
#print axioms originalOldVDenseNative_isPushout
#print axioms originalOldVDenseUNativeOrdered_isPushout
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstUWireSide
