import D5ActualOrdinaryReciprocalLineScheme
import HROriginalKMTwoChartMap

/-! The ordinary reciprocal line is over the same literal ground ring,
with the original scalar on both affine charts. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
open HROriginalKMPrincipalRingScheme
open AlgebraicGeometry.Scheme.HROriginalKMTwoChartGlue
universe u
variable (R : Type u) [CommRing R]

def nativeOrdinaryLineAffineToBase :
    Spec (CommRingCat.of (Polynomial R)) ⟶ Spec (CommRingCat.of R) :=
  exactSpecMap (Polynomial.C : R →+* Polynomial R)

private theorem nativeOrdinaryLineCommon_toBase :
    nativeOrdinaryLinePositiveSpec R ≫ nativeOrdinaryLineAffineToBase R =
      nativeOrdinaryLineInverseSpec R ≫ nativeOrdinaryLineAffineToBase R := by
  have h : (algebraMap (Polynomial R) (NativeOrdinaryLineLaurent R)).comp Polynomial.C =
      (nativeOrdinaryLineInverseRead R).comp Polynomial.C := by
    apply RingHom.ext
    intro a
    change algebraMap _ _ (Polynomial.C a) = nativeOrdinaryLineInverseRead R (Polynomial.C a)
    simp only [nativeOrdinaryLineInverseRead, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RingHom.comp_apply]
  simpa only [nativeOrdinaryLinePositiveSpec, nativeOrdinaryLineAffineToBase, nativeOrdinaryLineInverseSpec,
    exactPrincipalSpec, exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp] using
      congrArg (fun f : R →+* NativeOrdinaryLineLaurent R => Spec.map (CommRingCat.ofHom f)) h

def nativeOrdinaryReciprocalLineToBase :
    NativeOrdinaryReciprocalLine R ⟶ Spec (CommRingCat.of R) :=
  descend (nativeOrdinaryLinePositiveSpec R) (nativeOrdinaryLineInverseSpec R)
    (nativeOrdinaryLineAffineToBase R) (nativeOrdinaryLineAffineToBase R) (nativeOrdinaryLineCommon_toBase R)

theorem nativeOrdinaryReciprocalLineToBase_left :
    nativeOrdinaryReciprocalLineIncl R false ≫ nativeOrdinaryReciprocalLineToBase R =
      nativeOrdinaryLineAffineToBase R :=
  descend_left _ _ _ _ (nativeOrdinaryLineCommon_toBase R)

theorem nativeOrdinaryReciprocalLineToBase_right :
    nativeOrdinaryReciprocalLineIncl R true ≫ nativeOrdinaryReciprocalLineToBase R =
      nativeOrdinaryLineAffineToBase R :=
  descend_right _ _ _ _ (nativeOrdinaryLineCommon_toBase R)

#print axioms nativeOrdinaryReciprocalLineToBase_left
#print axioms nativeOrdinaryReciprocalLineToBase_right
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
end
