import D5GeoKMUniversalSixthActualChart
import Mathlib.Algebra.Polynomial.Monomial

/-! Literal elimination of A from C_u on the universal D(P_u).
The inverse sets A = -2(P+VQ)/H and preserves all ordered Cartan, V,
and Ẑ scalars. No such polynomial-domain claim is made after the
native completed pullback. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial (C X)
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OldUBasePuH := Localization.Away (oldUPu K * oldUH K)
def oldUBasePuHRead : OldUBase K →+* OldUBasePuH K := algebraMap _ _

omit [CharZero K] in
private theorem oldUBasePuH_P_isUnit : IsUnit (oldUBasePuHRead K (oldUPu K)) :=
  IsLocalization.Away.isUnit_of_dvd (S := OldUBasePuH K)
    (oldUPu K * oldUH K) ⟨oldUH K, rfl⟩

omit [CharZero K] in
private theorem oldUBasePuH_H_isUnit : IsUnit (oldUBasePuHRead K (oldUH K)) :=
  IsLocalization.Away.isUnit_of_dvd (S := OldUBasePuH K)
    (oldUPu K * oldUH K) ⟨oldUPu K, mul_comm _ _⟩

def oldU_AEliminated : OldUBasePuH K :=
  -(oldUBasePuHRead K (2 * (oldUP K + oldUV K * oldUQ K))) *
    ↑((oldUBasePuH_H_isUnit K).unit⁻¹)

theorem oldU_AEliminated_rel :
    oldU_AEliminated K * oldUBasePuHRead K (oldUH K) +
      oldUBasePuHRead K (2 * (oldUP K + oldUV K * oldUQ K)) = 0 := by
  rw [oldU_AEliminated, mul_assoc, Units.inv_mul_of_eq (oldUBasePuH_H_isUnit K).unit_spec,
    mul_one, neg_add_cancel]

private def oldU_AEval : Polynomial (OldUBase K) →+* OldUBasePuH K :=
  Polynomial.eval₂RingHom (oldUBasePuHRead K) (oldU_AEliminated K)

private theorem oldU_AEval_C (z : OldUBase K) :
    oldU_AEval K (C z) = oldUBasePuHRead K z :=
  Polynomial.eval₂_C _ _

private theorem oldU_AEval_X : oldU_AEval K X = oldU_AEliminated K :=
  Polynomial.eval₂_X _ _

private theorem oldU_AEval_kills : oldUIdeal K ≤ RingHom.ker (oldU_AEval K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = oldURelation K := Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simpa only [oldURelation, map_add, map_mul, oldU_AEval_C, oldU_AEval_X] using oldU_AEliminated_rel K

def oldUTriToBase : OldUChart K →+* OldUBasePuH K :=
  Ideal.Quotient.lift (oldUIdeal K) (oldU_AEval K)
    (fun _ h => RingHom.mem_ker.mp (oldU_AEval_kills K h))

theorem oldUTriToBase_C (z : OldUBase K) :
    oldUTriToBase K (oldUCoeff K z) = oldUBasePuHRead K z :=
  oldU_AEval_C K z

theorem oldUTriToBase_A : oldUTriToBase K (oldUA K) = oldU_AEliminated K :=
  oldU_AEval_X K

private theorem oldUTriToBase_P_isUnit : IsUnit (oldUTriToBase K (oldUCoeff K (oldUPu K))) := by
  rw [oldUTriToBase_C]
  exact oldUBasePuH_P_isUnit K

def oldUPuToBasePuH : OldUPrincipal K →+* OldUBasePuH K :=
  IsLocalization.Away.lift (S := OldUPrincipal K) (g := oldUTriToBase K)
    (oldUCoeff K (oldUPu K)) (oldUTriToBase_P_isUnit K)

theorem oldUPuToBasePuH_read (a : OldUChart K) :
    oldUPuToBasePuH K (oldUPrincipalRead K a) = oldUTriToBase K a :=
  IsLocalization.Away.lift_eq (S := OldUPrincipal K) (g := oldUTriToBase K)
    (oldUCoeff K (oldUPu K)) (oldUTriToBase_P_isUnit K) a

def oldUBaseToPu : OldUBase K →+* OldUPrincipal K := (oldUPrincipalRead K).comp (oldUCoeff K)

private theorem oldUBaseToPu_PuH_isUnit : IsUnit (oldUBaseToPu K (oldUPu K * oldUH K)) := by
  rw [map_mul]
  exact (IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))).mul
    (actual_oldU_H_unit_on_universal_Pu K)

def oldUBasePuHToPu : OldUBasePuH K →+* OldUPrincipal K :=
  IsLocalization.Away.lift (S := OldUBasePuH K) (g := oldUBaseToPu K)
    (oldUPu K * oldUH K) (oldUBaseToPu_PuH_isUnit K)

theorem oldUBasePuHToPu_read (z : OldUBase K) :
    oldUBasePuHToPu K (oldUBasePuHRead K z) = oldUBaseToPu K z :=
  IsLocalization.Away.lift_eq (S := OldUBasePuH K) (g := oldUBaseToPu K)
    (oldUPu K * oldUH K) (oldUBaseToPu_PuH_isUnit K) z

private theorem oldUBasePuHToPu_A :
    oldUBasePuHToPu K (oldU_AEliminated K) = oldUPrincipalRead K (oldUA K) := by
  let h := oldUBaseToPu K (oldUH K)
  let b := oldUBaseToPu K (2 * (oldUP K + oldUV K * oldUQ K))
  have hU : IsUnit h := actual_oldU_H_unit_on_universal_Pu K
  have ht : oldUBasePuHToPu K (oldU_AEliminated K) * h + b = 0 := by
    have hv := congrArg (oldUBasePuHToPu K) (oldU_AEliminated_rel K)
    rw [(oldUBasePuHToPu K).map_add, (oldUBasePuHToPu K).map_mul, (oldUBasePuHToPu K).map_zero,
      oldUBasePuHToPu_read, oldUBasePuHToPu_read] at hv
    exact hv
  have ha : oldUPrincipalRead K (oldUA K) * h + b = 0 := by
    have hv := congrArg (oldUPrincipalRead K) (actual_oldU_rel K)
    rw [(oldUPrincipalRead K).map_add, (oldUPrincipalRead K).map_mul, (oldUPrincipalRead K).map_zero] at hv
    exact hv
  exact hU.mul_right_cancel (add_right_cancel (ht.trans ha.symm))

theorem oldUBasePuHToPu_fromPu :
    (oldUBasePuHToPu K).comp (oldUPuToBasePuH K) = RingHom.id (OldUPrincipal K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUCoeff K (oldUPu K)))
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change oldUBasePuHToPu K (oldUPuToBasePuH K (oldUPrincipalRead K (oldUCoeff K a))) =
      oldUPrincipalRead K (oldUCoeff K a)
    rw [oldUPuToBasePuH_read, oldUTriToBase_C, oldUBasePuHToPu_read]
    rfl
  · change oldUBasePuHToPu K (oldUPuToBasePuH K (oldUPrincipalRead K (oldUA K))) =
      oldUPrincipalRead K (oldUA K)
    rw [oldUPuToBasePuH_read, oldUTriToBase_A]
    exact oldUBasePuHToPu_A K

theorem oldUPuToBasePuH_fromBase :
    (oldUPuToBasePuH K).comp (oldUBasePuHToPu K) = RingHom.id (OldUBasePuH K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldUPu K * oldUH K))
  apply RingHom.ext
  intro a
  change oldUPuToBasePuH K (oldUBasePuHToPu K (oldUBasePuHRead K a)) = oldUBasePuHRead K a
  rw [oldUBasePuHToPu_read]
  change oldUPuToBasePuH K (oldUPrincipalRead K (oldUCoeff K a)) = _
  rw [oldUPuToBasePuH_read, oldUTriToBase_C]

def oldUPuEliminationEquiv : OldUPrincipal K ≃+* OldUBasePuH K :=
  RingEquiv.ofRingHom (oldUPuToBasePuH K) (oldUBasePuHToPu K)
    (oldUPuToBasePuH_fromBase K) (oldUBasePuHToPu_fromPu K)

theorem oldUPuElimination_read (z : OldUBase K) :
    oldUPuEliminationEquiv K (oldUBaseToPu K z) = oldUBasePuHRead K z := by
  change oldUPuToBasePuH K (oldUPrincipalRead K (oldUCoeff K z)) = _
  rw [oldUPuToBasePuH_read, oldUTriToBase_C]

#print axioms oldU_AEliminated_rel
#print axioms oldUTriToBase_C
#print axioms oldUTriToBase_A
#print axioms oldUBasePuHToPu_fromPu
#print axioms oldUPuToBasePuH_fromBase
#print axioms oldUPuEliminationEquiv
#print axioms oldUPuElimination_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
