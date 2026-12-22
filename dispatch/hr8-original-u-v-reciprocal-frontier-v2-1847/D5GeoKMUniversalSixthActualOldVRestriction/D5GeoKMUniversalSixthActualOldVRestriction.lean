import D5GeoKMUniversalSixthActualVInjection
import D5GeoKMW4ActualDenseFactorization

/-! The exact old universal v-chart restricts to the sixth V-overlap:
U is V⁻¹, the same five ordered b_i are unchanged, Y' is H·U², and
X' is the independently cleared X'·V³ times U³. Their relation is
verified before descending to the already accepted OldVChart. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance oldVUChartRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance oldVUChartModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance oldVUChartAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (oldVUChartModule K).toDistribMulAction

def universalSixthChartRead : OldUChart K →+* OldUPrincipalV K :=
  (oldUPrincipalVRead K).comp (oldUPrincipalRead K)

def universalSixthBaseRead : OldUBase K →+* OldUPrincipalV K :=
  (universalSixthChartRead K).comp (oldUCoeff K)

def universalSixthVReciprocal : OldUPrincipalV K :=
  IsLocalization.Away.invSelf (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

omit [CharZero K] in
theorem universalSixth_V_mul_reciprocal :
    universalSixthBaseRead K (oldUV K) * universalSixthVReciprocal K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))

private def universalSixthCartanVar : Option (Fin 5) → OldUPrincipalV K
  | none => universalSixthVReciprocal K
  | some j => universalSixthBaseRead K (oldURoot K j)

def universalOldVCartanToSixth : Cartan K →+* OldUPrincipalV K :=
  MvPolynomial.eval₂Hom ((universalSixthBaseRead K).comp MvPolynomial.C) (universalSixthCartanVar K)

omit [CharZero K] in
theorem universalOldVCartanToSixth_U :
    universalOldVCartanToSixth K (MvPolynomial.X none) = universalSixthVReciprocal K :=
  MvPolynomial.eval₂Hom_X' _ _ _

omit [CharZero K] in
theorem universalOldVCartanToSixth_root (j : Fin 5) :
    universalOldVCartanToSixth K (MvPolynomial.X (some j)) = universalSixthBaseRead K (oldURoot K j) :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem universalOldVCartanToSixth_ell (j : Fin 5) :
    universalOldVCartanToSixth K (ell K j) = universalSixthVReciprocal K *
      universalSixthBaseRead K (oldULambda K j) := by
  rw [ell, map_add, universalOldVCartanToSixth_U, universalOldVCartanToSixth_root]
  rw [oldULambda, map_add, map_one, map_mul]
  let u₀ := universalSixthVReciprocal K
  let v₀ := universalSixthBaseRead K (oldUV K)
  let b₀ := universalSixthBaseRead K (oldURoot K j)
  change u₀ + b₀ = u₀ * (1 + b₀ * v₀)
  have hu : v₀ * u₀ = 1 := universalSixth_V_mul_reciprocal K
  calc
    _ = u₀ + b₀ * (v₀ * u₀) := by rw [hu, mul_one]
    _ = _ := by ring

theorem universalOldVCartanToSixth_Pv :
    universalOldVCartanToSixth K (vProduct K) = universalSixthVReciprocal K ^ 5 *
      universalSixthBaseRead K (oldUPu K) := by
  have hV : vProduct K = ∏ j : Fin 5, ell K j := (Fin.prod_univ_five (ell K)).symm
  have hU : universalSixthBaseRead K (oldUPu K) =
      ∏ j : Fin 5, universalSixthBaseRead K (oldULambda K j) :=
    map_prod (universalSixthBaseRead K) (oldULambda K) Finset.univ
  calc
    _ = ∏ j : Fin 5, universalOldVCartanToSixth K (ell K j) := by rw [hV, map_prod]
    _ = ∏ j : Fin 5, universalSixthVReciprocal K * universalSixthBaseRead K (oldULambda K j) :=
      Finset.prod_congr rfl (fun j _ => universalOldVCartanToSixth_ell K j)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hU]

def universalOldVXOnSixth : OldUPrincipalV K :=
  universalSixthChartRead K (oldU_XCleared K) * universalSixthVReciprocal K ^ 3

def universalOldVYOnSixth : OldUPrincipalV K :=
  universalSixthBaseRead K (oldUH K) * universalSixthVReciprocal K ^ 2

theorem universalOldVRelationOnSixth :
    universalOldVXOnSixth K * universalOldVYOnSixth K +
      2 * universalOldVCartanToSixth K (vProduct K) = 0 := by
  rw [universalOldVCartanToSixth_Pv]
  let x₀ := universalSixthChartRead K (oldU_XCleared K)
  let h₀ := universalSixthBaseRead K (oldUH K)
  let p₀ := universalSixthBaseRead K (oldUPu K)
  let u₀ := universalSixthVReciprocal K
  have h : h₀ * x₀ + 2 * p₀ = 0 := by
    have e := congrArg (universalSixthChartRead K) (actual_oldU_H_mul_XCleared K)
    simpa only [map_add, map_mul, map_ofNat, map_zero] using e
  change (x₀ * u₀ ^ 3) * (h₀ * u₀ ^ 2) + 2 * (u₀ ^ 5 * p₀) = 0
  calc
    _ = u₀ ^ 5 * (h₀ * x₀ + 2 * p₀) := by ring
    _ = _ := by rw [h, mul_zero]

private def universalOldVVarOnSixth : Bool → OldUPrincipalV K
  | false => universalOldVXOnSixth K
  | true => universalOldVYOnSixth K

private def universalOldVRawToSixth : OldVPoly K →+* OldUPrincipalV K :=
  MvPolynomial.eval₂Hom (universalOldVCartanToSixth K) (universalOldVVarOnSixth K)

omit [CharZero K] in
private theorem universalOldVRaw_C (a : Cartan K) :
    universalOldVRawToSixth K (MvPolynomial.C a) = universalOldVCartanToSixth K a :=
  MvPolynomial.eval₂Hom_C _ _ _

omit [CharZero K] in
private theorem universalOldVRaw_X (j : Bool) :
    universalOldVRawToSixth K (MvPolynomial.X j) = universalOldVVarOnSixth K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem universalOldVRaw_kills :
    oldVChartIdeal K ≤ RingHom.ker (universalOldVRawToSixth K) := by
  apply Ideal.span_le.mpr
  intro p hp
  have h : p = MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K) :=
    Set.mem_singleton_iff.mp hp
  subst p
  apply RingHom.mem_ker.mpr
  simpa only [map_add, map_mul, map_ofNat, universalOldVRaw_C, universalOldVRaw_X,
    universalOldVVarOnSixth] using universalOldVRelationOnSixth K

def universalOldVToSixth : OldVChart K →+* OldUPrincipalV K :=
  Ideal.Quotient.lift (oldVChartIdeal K) (universalOldVRawToSixth K)
    (fun _ h => RingHom.mem_ker.mp (universalOldVRaw_kills K h))

theorem universalOldVToSixth_C (a : Cartan K) :
    universalOldVToSixth K (oldVCoeff K a) = universalOldVCartanToSixth K a :=
  universalOldVRaw_C K a

theorem universalOldVToSixth_X :
    universalOldVToSixth K (oldVX K) = universalOldVXOnSixth K :=
  universalOldVRaw_X K false

theorem universalOldVToSixth_Y :
    universalOldVToSixth K (oldVY K) = universalOldVYOnSixth K :=
  universalOldVRaw_X K true

private theorem universalOldVToSixth_Pv_isUnit :
    IsUnit (universalOldVToSixth K (oldVProduct K)) := by
  change IsUnit (universalOldVToSixth K (oldVCoeff K (vProduct K)))
  rw [universalOldVToSixth_C, universalOldVCartanToSixth_Pv]
  have hp : IsUnit (universalSixthBaseRead K (oldUPu K)) :=
    IsUnit.map (oldUPrincipalVRead K) (IsLocalization.Away.algebraMap_isUnit
      (S := OldUPrincipal K) (oldUCoeff K (oldUPu K)))
  have hv : IsUnit (universalSixthVReciprocal K) :=
    isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (universalSixth_V_mul_reciprocal K))
  exact (hv.pow 5).mul hp

def universalOldVDenseToSixth : OldVDense K →+* OldUPrincipalV K :=
  IsLocalization.Away.lift (S := OldVDense K) (g := universalOldVToSixth K) (oldVProduct K)
    (universalOldVToSixth_Pv_isUnit K)

theorem universalOldVDenseToSixth_read (a : OldVChart K) :
    universalOldVDenseToSixth K (oldVOpen K a) = universalOldVToSixth K a :=
  IsLocalization.Away.lift_eq (S := OldVDense K) (g := universalOldVToSixth K) (oldVProduct K)
    (universalOldVToSixth_Pv_isUnit K) a

#print axioms universalSixth_V_mul_reciprocal
#print axioms universalOldVCartanToSixth_ell
#print axioms universalOldVCartanToSixth_Pv
#print axioms universalOldVRelationOnSixth
#print axioms universalOldVToSixth_C
#print axioms universalOldVToSixth_X
#print axioms universalOldVToSixth_Y
#print axioms universalOldVDenseToSixth_read

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
