import D5GeoKMUniversalSixthActualVInjection
import Mathlib.Tactic.NormNum

/-! The single literal old chart point with all roots zero, V=Ẑ=1,
lives on D(P_u H) and also on its V-open. It witnesses the same
nonempty overlap on all six charts after only the original disk arc;
it is not a point of the completed closed fibre of the contraction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def originalCommonOffValues : OldUParam → K
  | .v => 1
  | .z => 1
  | .root _ => 0

def originalCommonOffBase : OldUBase K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (originalCommonOffValues K)

theorem originalCommonOffBase_V : originalCommonOffBase K (oldUV K) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalCommonOffBase_Z : originalCommonOffBase K (oldUZ K) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem originalCommonOffBase_root (j : Fin 5) :
    originalCommonOffBase K (oldURoot K j) = 0 := MvPolynomial.eval₂Hom_X' _ _ _

theorem originalCommonOffBase_Pu : originalCommonOffBase K (oldUPu K) = 1 := by
  rw [oldUPu, map_prod]
  apply Finset.prod_eq_one
  intro j _
  rw [oldULambda, map_add, map_one, map_mul, originalCommonOffBase_root, zero_mul, add_zero]

theorem originalCommonOffBase_H : originalCommonOffBase K (oldUH K) = 2 := by
  rw [oldUH, map_add, map_one, map_mul, map_pow, originalCommonOffBase_V, originalCommonOffBase_Z]
  norm_num

variable [CharZero K]

private theorem originalCommonOff_PuH_unit : IsUnit (originalCommonOffBase K (oldUPu K * oldUH K)) := by
  rw [map_mul, originalCommonOffBase_Pu, originalCommonOffBase_H, one_mul]
  exact isUnit_iff_ne_zero.mpr (by norm_num)

def originalCommonOffBaseLoc : OldUBasePuH K →+* K :=
  IsLocalization.Away.lift (S := OldUBasePuH K) (g := originalCommonOffBase K)
    (oldUPu K * oldUH K) (originalCommonOff_PuH_unit K)

def originalCommonOffPu : OldUPrincipal K →+* K :=
  (originalCommonOffBaseLoc K).comp (oldUPuEliminationEquiv K).toRingHom

theorem originalCommonOffPu_read (a : OldUBase K) :
    originalCommonOffPu K (oldUBaseToPu K a) = originalCommonOffBase K a := by
  change originalCommonOffBaseLoc K (oldUPuEliminationEquiv K (oldUBaseToPu K a)) = _
  rw [oldUPuElimination_read]
  exact IsLocalization.Away.lift_eq (S := OldUBasePuH K) (g := originalCommonOffBase K)
    (oldUPu K * oldUH K) (originalCommonOff_PuH_unit K) a

private theorem originalCommonOff_PuV_unit : IsUnit (originalCommonOffPu K (oldUBaseToPu K (oldUV K))) := by
  rw [originalCommonOffPu_read, originalCommonOffBase_V]
  exact isUnit_one

def originalCommonOffPuV : OldUPrincipalV K →+* K :=
  IsLocalization.Away.lift (S := OldUPrincipalV K) (g := originalCommonOffPu K)
    (oldUBaseToPu K (oldUV K)) (originalCommonOff_PuV_unit K)

theorem originalCommonOffPuV_read (a : OldUPrincipal K) :
    originalCommonOffPuV K (oldUPrincipalVRead K a) = originalCommonOffPu K a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipalV K) (g := originalCommonOffPu K)
    (oldUBaseToPu K (oldUV K)) (originalCommonOff_PuV_unit K) a

#print axioms originalCommonOffBase_Z
#print axioms originalCommonOffBase_root
#print axioms originalCommonOffBase_Pu
#print axioms originalCommonOffBase_H
#print axioms originalCommonOffPu_read
#print axioms originalCommonOffPuV_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
