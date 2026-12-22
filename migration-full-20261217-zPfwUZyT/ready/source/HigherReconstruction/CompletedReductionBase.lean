import HigherReconstruction.ScalarExteriorReduction
import HigherReconstruction.KoszulAugmentedHomology

/-!
# Base of the corrected-axis comparison on the actual rings

Start from the certified pure a-Koszul augmentation. Its literal
coefficient projection is s=1,z=y, retaining u; the target with no
corrected generators is the exterior algebra on a zero module.
-/

namespace HigherReconstruction.CompletedReductionBase

open CompletedDiagonalOperators CompletedDiagonalFormal CompletedDiagonalSpecialization
open KoszulExteriorCone KoszulAugmentedHomology ExteriorCoordinates PairedExteriorReduction

noncomputable section



variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]

abbrev BaseCarrier (k I : Type*) [CommRing k] := Ext (S k I) (V k I)
abbrev ScalarCarrier (k I : Type*) [CommRing k] := Ext (Target k I) (Fin 0 → Target k I)

def pureSpecAug : BaseCarrier k I →+* Target k I := specialize.comp aug.toRingHom

omit [DecidableEq I] in
theorem pureSpecAug_quotient (x : BaseCarrier k I) :
    (quotientEquiv (k := k) (I := I)) (quotientAug diagonalIdeal x) = pureSpecAug x := rfl

omit [DecidableEq I] in
theorem pureSpecAug_zero (x : BaseCarrier k I) :
    pureSpecAug x = 0 ↔ quotientAug diagonalIdeal x = 0 := by
  rw [← pureSpecAug_quotient]
  constructor
  · intro h
    apply (quotientEquiv (k := k) (I := I)).injective
    rw [h, map_zero]
  · intro h
    rw [h, map_zero]

/-- The exact augmentation on the original pure Koszul complex, already
over the explicit specialized coefficient ring. -/
def baseReduction :=
  scalarReduction (R := S k I) (T := Target k I) (V := V k I)
    (specialize (k := k) (I := I)) (specialize_surjective (k := k) (I := I))
    (aDot (k := k) (I := I)) (diagonalIdeal (k := k) (I := I))
    (specialize_kernel (k := k) (I := I)) (CompletedPureKoszul.actual_pure_exact (k := k) (I := I))

theorem baseReduction_apply (x : BaseCarrier k I) :
    (baseReduction (k := k) (I := I)).proj x =
      algebraMap (Target k I) (ScalarCarrier k I) (pureSpecAug (k := k) (I := I) x) :=
  scalarProj_apply (R := S k I) (T := Target k I) (V := V k I)
    (specialize (k := k) (I := I)) x

#print axioms pureSpecAug_zero
#print axioms baseReduction
#print axioms baseReduction_apply

end

end HigherReconstruction.CompletedReductionBase

