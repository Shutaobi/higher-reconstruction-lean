import D5GeoKMUniversalSixthActualPolynomial
import D5GeoKMUniversalResidualDenseEquiv
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! The original old B=Ŷ−S=X'−2G is nonzero even on the actual old
D(P_v), hence in every original pivot E_r. The exact original witness
has U=1, b_i=0, X'=-1, Y'=2, so Ẑ=1, G=0 and B=-1. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

local instance vWitnessRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance vWitnessModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance vWitnessAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (vWitnessModule K).toDistribMulAction

def originalOldVU : OldVChart K := oldVCoeff K (MvPolynomial.X none)
def originalOldVZ : OldVChart K := oldVY K - originalOldVU K ^ 2

private def originalOldVParamVar : OldUParam → OldVChart K
  | .v => 0
  | .z => originalOldVZ K
  | .root j => oldVCoeff K (MvPolynomial.X (some j))

def originalOldVParamRead : OldUBase K →+* OldVChart K :=
  MvPolynomial.eval₂Hom ((oldVCoeff K).comp MvPolynomial.C) (originalOldVParamVar K)

def originalOldVG : OldVChart K :=
  (originalOldVU K + originalOldVParamRead K (oldUSigma K 1)) *
    (originalOldVZ K - originalOldVU K ^ 2) -
    originalOldVParamRead K (oldUSigma K 2) * originalOldVU K -
    originalOldVParamRead K (oldUSigma K 3)

def originalOldVB : OldVChart K := oldVX K - 2 * originalOldVG K

private def oldVWitnessCartanVar : Option (Fin 5) → K
  | none => 1
  | some _ => 0

private def oldVWitnessCartan : Cartan K →+* K :=
  MvPolynomial.eval₂Hom (RingHom.id K) (oldVWitnessCartanVar K)

private theorem oldVWitnessCartan_U : oldVWitnessCartan K (MvPolynomial.X none) = 1 :=
  MvPolynomial.eval₂Hom_X' _ _ _
private theorem oldVWitnessCartan_root (j : Fin 5) :
    oldVWitnessCartan K (MvPolynomial.X (some j)) = 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem oldVWitnessCartan_ell (j : Fin 5) : oldVWitnessCartan K (ell K j) = 1 := by
  rw [ell, map_add, oldVWitnessCartan_U, oldVWitnessCartan_root, add_zero]

private theorem oldVWitnessCartan_Pv : oldVWitnessCartan K (vProduct K) = 1 := by
  simp only [vProduct, headProduct, map_mul, oldVWitnessCartan_ell, mul_one]

private def oldVWitnessVar : Bool → K
  | false => -1
  | true => 2
private def oldVWitnessRaw : OldVPoly K →+* K :=
  MvPolynomial.eval₂Hom (oldVWitnessCartan K) (oldVWitnessVar K)
private theorem oldVWitnessRaw_C (a : Cartan K) :
    oldVWitnessRaw K (MvPolynomial.C a) = oldVWitnessCartan K a := MvPolynomial.eval₂Hom_C _ _ _
private theorem oldVWitnessRaw_X (j : Bool) :
    oldVWitnessRaw K (MvPolynomial.X j) = oldVWitnessVar K j := MvPolynomial.eval₂Hom_X' _ _ _

private theorem oldVWitnessRaw_kills : oldVChartIdeal K ≤ RingHom.ker (oldVWitnessRaw K) := by
  apply Ideal.span_le.mpr
  intro q hq
  have he : q = MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K) :=
    Set.mem_singleton_iff.mp hq
  subst q
  apply RingHom.mem_ker.mpr
  simp only [map_mul, map_add, oldVWitnessRaw_C, oldVWitnessRaw_X, oldVWitnessVar,
    oldVWitnessCartan_Pv, map_ofNat, mul_one, neg_one_mul, neg_add_cancel]

private def oldVWitnessChart : OldVChart K →+* K :=
  Ideal.Quotient.lift (oldVChartIdeal K) (oldVWitnessRaw K)
    (fun _ h => RingHom.mem_ker.mp (oldVWitnessRaw_kills K h))

private theorem oldVWitnessChart_C (a : Cartan K) :
    oldVWitnessChart K (oldVCoeff K a) = oldVWitnessCartan K a := oldVWitnessRaw_C K a
private theorem oldVWitnessChart_X : oldVWitnessChart K (oldVX K) = -1 := oldVWitnessRaw_X K false
private theorem oldVWitnessChart_Y : oldVWitnessChart K (oldVY K) = 2 := oldVWitnessRaw_X K true

private theorem oldVWitnessChart_U : oldVWitnessChart K (originalOldVU K) = 1 :=
  (oldVWitnessChart_C K _).trans (oldVWitnessCartan_U K)
private theorem oldVWitnessChart_Z : oldVWitnessChart K (originalOldVZ K) = 1 := by
  rw [originalOldVZ, map_sub, map_pow, oldVWitnessChart_Y, oldVWitnessChart_U]
  norm_num

private theorem oldVWitness_baseRoot (j : Fin 5) :
    oldVWitnessChart K (originalOldVParamRead K (oldURoot K j)) = 0 := by
  have h : originalOldVParamRead K (oldURoot K j) = oldVCoeff K (MvPolynomial.X (some j)) :=
    MvPolynomial.eval₂Hom_X' _ _ _
  rw [h, oldVWitnessChart_C, oldVWitnessCartan_root]

private theorem oldVWitness_sigma (n : ℕ) (hn : 0 < n) :
    oldVWitnessChart K (originalOldVParamRead K (oldUSigma K n)) = 0 := by
  let f := (oldVWitnessChart K).comp (originalOldVParamRead K)
  change f (oldUSigma K n) = 0
  rw [oldUSigma, map_sum]
  apply Finset.sum_eq_zero
  intro J hJ
  have hCard : J.card = n := (Finset.mem_powersetCard.mp hJ).2
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (hCard.symm ▸ hn)
  rw [map_prod]
  exact Finset.prod_eq_zero hk (oldVWitness_baseRoot K k)

private theorem oldVWitnessChart_B : oldVWitnessChart K (originalOldVB K) = -1 := by
  simp only [originalOldVB, originalOldVG, map_sub, map_add, map_mul, map_pow, map_ofNat,
    oldVWitnessChart_X, oldVWitnessChart_U, oldVWitnessChart_Z,
    oldVWitness_sigma K 1 (by decide), oldVWitness_sigma K 2 (by decide), oldVWitness_sigma K 3 (by decide)]
  norm_num

private theorem oldVWitnessChart_Pv_unit : IsUnit (oldVWitnessChart K (oldVProduct K)) := by
  change IsUnit (oldVWitnessChart K (oldVCoeff K (vProduct K)))
  rw [oldVWitnessChart_C, oldVWitnessCartan_Pv]
  exact isUnit_one

def oldVWitnessOnPv : OldVDense K →+* K :=
  IsLocalization.Away.lift (S := OldVDense K) (g := oldVWitnessChart K)
    (oldVProduct K) (oldVWitnessChart_Pv_unit K)

theorem oldVWitness_reads_B : oldVWitnessOnPv K (oldVOpen K (originalOldVB K)) = -1 :=
  (IsLocalization.Away.lift_eq (S := OldVDense K) (g := oldVWitnessChart K)
    (oldVProduct K) (oldVWitnessChart_Pv_unit K) (originalOldVB K)).trans (oldVWitnessChart_B K)

variable [CharZero K]

theorem oldVDense_actual_B_ne_zero : oldVOpen K (originalOldVB K) ≠ 0 := by
  intro h
  have h0 := oldVWitness_reads_B K
  rw [h, map_zero] at h0
  exact (by norm_num : (0 : K) ≠ -1) h0

theorem residualDenseSigma_on_actual_old (r : Fin 5) :
    (residualDenseSigma K r).comp (oldToResidual K r) = oldVOpen K := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualDenseSigma K r (oldToResidual K r (oldVCoeff K a)) = gCoeff K a
    rw [oldToResidual_C, residualDenseSigma_C]
  · intro j
    cases j
    · change residualDenseSigma K r (oldToResidual K r (oldVX K)) = gX K
      rw [oldToResidual_X, residualDenseSigma_oldX]
    · change residualDenseSigma K r (oldToResidual K r (oldVY K)) = gY K
      rw [oldToResidual_Y, residualDenseSigma_oldY]

theorem originalPivot_B_ne_zero (r : Fin 5) :
    oldToResidual K r (originalOldVB K) ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun (residualDenseSigma_on_actual_old K r) (originalOldVB K)
  change residualDenseSigma K r (oldToResidual K r (originalOldVB K)) = oldVOpen K (originalOldVB K) at he
  rw [h, map_zero] at he
  exact oldVDense_actual_B_ne_zero K he.symm

#print axioms oldVWitness_reads_B
#print axioms oldVDense_actual_B_ne_zero
#print axioms residualDenseSigma_on_actual_old
#print axioms originalPivot_B_ne_zero

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
