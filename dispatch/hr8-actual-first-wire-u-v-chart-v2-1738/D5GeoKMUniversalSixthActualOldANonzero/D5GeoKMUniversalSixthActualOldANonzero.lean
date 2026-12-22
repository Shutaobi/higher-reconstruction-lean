import D5GeoKMUniversalSixthActualVInjection
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! The first original K–M coordinate A is nonzero on the genuine
universal sixth ring D(P_u). At (b_i,V,Ẑ,A)=(0,0,1,-2) all original
relations hold and P_u reads 1. The point is used only to prove that
A is a nonzero element before the actual saturation argument. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial (C X)
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def oldUCenterParam : OldUParam → K
  | .z => 1
  | _ => 0

private def oldUCenterBase : OldUBase K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (oldUCenterParam K)

private theorem oldUCenter_baseV : oldUCenterBase K (oldUV K) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem oldUCenter_baseZ : oldUCenterBase K (oldUZ K) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem oldUCenter_baseRoot (j : Fin 5) : oldUCenterBase K (oldURoot K j) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem oldUCenter_sigma (n : ℕ) (hn : 0 < n) : oldUCenterBase K (oldUSigma K n) = 0 := by
  rw [oldUSigma, map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  have hc : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (hc.symm ▸ hn)
  rw [map_prod]
  exact Finset.prod_eq_zero hk (oldUCenter_baseRoot K k)

private theorem oldUCenter_H : oldUCenterBase K (oldUH K) = 1 := by
  rw [oldUH, map_add, map_one, map_mul, map_pow, oldUCenter_baseV]
  norm_num

private theorem oldUCenter_P : oldUCenterBase K (oldUP K) = 1 := by
  simp only [oldUP, map_add, map_sub, map_mul, map_pow, oldUCenter_baseZ,
    oldUCenter_sigma K 2 (by decide), oldUCenter_sigma K 4 (by decide)]
  norm_num

private theorem oldUCenter_Pu : oldUCenterBase K (oldUPu K) = 1 := by
  rw [oldUPu, map_prod]
  apply Finset.prod_eq_one
  intro j _
  rw [oldULambda, map_add, map_one, map_mul, oldUCenter_baseV, mul_zero, add_zero]

private def oldUCenterRaw : Polynomial (OldUBase K) →+* K :=
  Polynomial.eval₂RingHom (oldUCenterBase K) (-(2 : K))

private theorem oldUCenterRaw_C (a : OldUBase K) : oldUCenterRaw K (C a) = oldUCenterBase K a :=
  Polynomial.eval₂_C _ _
private theorem oldUCenterRaw_X : oldUCenterRaw K X = -(2 : K) :=
  Polynomial.eval₂_X _ _

private theorem oldUCenterRaw_kills : oldUIdeal K ≤ RingHom.ker (oldUCenterRaw K) := by
  apply Ideal.span_le.mpr
  intro a ha
  have hh : a = oldURelation K := Set.mem_singleton_iff.mp ha
  subst a
  apply RingHom.mem_ker.mpr
  simp only [oldURelation, map_add, map_mul, oldUCenterRaw_C, oldUCenterRaw_X, map_ofNat,
    oldUCenter_H, oldUCenter_P, oldUCenter_baseV, zero_mul, add_zero, mul_one, neg_add_cancel]

private def oldUCenterChart : OldUChart K →+* K :=
  Ideal.Quotient.lift (oldUIdeal K) (oldUCenterRaw K)
    (fun _ h => RingHom.mem_ker.mp (oldUCenterRaw_kills K h))

private theorem oldUCenterChart_A : oldUCenterChart K (oldUA K) = -(2 : K) := oldUCenterRaw_X K
private theorem oldUCenterChart_Pu : oldUCenterChart K (oldUCoeff K (oldUPu K)) = 1 :=
  (oldUCenterRaw_C K (oldUPu K)).trans (oldUCenter_Pu K)

private theorem oldUCenterChart_Pu_unit : IsUnit (oldUCenterChart K (oldUCoeff K (oldUPu K))) := by
  rw [oldUCenterChart_Pu]
  exact isUnit_one

def oldUCenterWitnessOnPu : OldUPrincipal K →+* K :=
  IsLocalization.Away.lift (S := OldUPrincipal K) (g := oldUCenterChart K)
    (oldUCoeff K (oldUPu K)) (oldUCenterChart_Pu_unit K)

theorem oldUCenterWitness_reads_A :
    oldUCenterWitnessOnPu K (oldUPrincipalRead K (oldUA K)) = -(2 : K) :=
  (IsLocalization.Away.lift_eq (S := OldUPrincipal K) (g := oldUCenterChart K)
    (oldUCoeff K (oldUPu K)) (oldUCenterChart_Pu_unit K) (oldUA K)).trans (oldUCenterChart_A K)

variable [CharZero K]

theorem oldUPrincipal_A_ne_zero : oldUPrincipalRead K (oldUA K) ≠ 0 := by
  intro ha
  have hz := oldUCenterWitness_reads_A K
  rw [ha, map_zero] at hz
  exact (by norm_num : (0 : K) ≠ -2) hz

theorem oldUPrincipalV_A_ne_zero : oldUPrincipalVRead K (oldUPrincipalRead K (oldUA K)) ≠ 0 := by
  intro ha
  apply oldUPrincipal_A_ne_zero K
  apply oldUPrincipalVRead_injective K
  rwa [map_zero]

#print axioms oldUCenterWitness_reads_A
#print axioms oldUPrincipal_A_ne_zero
#print axioms oldUPrincipalV_A_ne_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
