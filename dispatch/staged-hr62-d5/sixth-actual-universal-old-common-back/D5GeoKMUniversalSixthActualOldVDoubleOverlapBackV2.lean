import D5GeoKMUniversalSixthActualOldVDoubleOverlapBase

/-! Genuine reverse C_u arrow to the common old D(U P_v). Eliminating B
gives A=U(X'−2G). Multiplying its defining C_u relation by the existing
unit V⁴ gives the literal old relation multiplied by V⁵. The source,
target, and all root and ratio names are unchanged. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open Polynomial (C X)
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance exactVRingForReverse : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance exactVModuleForReverse : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance exactVActionForReverse : DistribMulAction (OldVChart K) (OldVChart K) :=
  (exactVModuleForReverse K).toDistribMulAction

def exactOldU_AOnVDenseU : OldVDenseU K :=
  exactOldVDenseU_U K * (exactOldVDenseU_X K - 2 * exactOldVDenseU_G K)

private theorem exactOldVDenseU_rel :
    exactOldVDenseU_X K * exactOldVDenseU_Y K + 2 * exactOldVDenseUCartan K (vProduct K) = 0 := by
  have h : oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
    change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
      oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
    rw [← map_mul, ← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  let f : OldVChart K →+* OldVDenseU K :=
    (exactOldVDenseURead K).comp (oldVOpen K)
  have h' : f (oldVX K) * f (oldVY K) + f (oldVCoeff K (2 * vProduct K)) = 0 := by
    simpa only [map_add, map_mul, map_zero] using congrArg f h
  have h₂ : f (oldVCoeff K (2 * vProduct K)) = 2 * exactOldVDenseUCartan K (vProduct K) := by
    change exactOldVDenseUCartan K (2 * vProduct K) = _
    rw [map_mul, map_ofNat]
  change exactOldVDenseU_X K * exactOldVDenseU_Y K + f (oldVCoeff K (2 * vProduct K)) = 0 at h'
  rwa [h₂] at h'

private theorem exactOldVDenseU_V_isUnit : IsUnit (exactOldVDenseU_V K) :=
  isUnit_of_mul_eq_one _ _ ((mul_comm _ _).trans (exactOldVDenseU_UV K))

theorem exactOldU_relationOnVDenseU :
    exactOldU_AOnVDenseU K * exactOldUBaseToVDenseU K (oldUH K) +
      exactOldUBaseToVDenseU K (2 * (oldUP K + oldUV K * oldUQ K)) = 0 := by
  let f := exactOldUBaseToVDenseU K
  let v₀ := exactOldVDenseU_V K
  let u₀ := exactOldVDenseU_U K
  let x₀ := exactOldVDenseU_X K
  let y₀ := exactOldVDenseU_Y K
  let g₀ := exactOldVDenseU_G K
  let pᵥ := exactOldVDenseUCartan K (vProduct K)
  let h₀ := f (oldUH K)
  let p₀ := f (oldUP K)
  let q₀ := f (oldUQ K)
  let a₀ := exactOldU_AOnVDenseU K
  have hV : f (oldUV K) = v₀ := exactOldUBaseToVDenseU_V K
  have hH : h₀ = y₀ * v₀ ^ 2 := exactOldUBaseToVDenseU_H K
  have hG : f (oldUGCleared K) = v₀ ^ 3 * g₀ := exactOldUBaseToVDenseU_GCleared K
  have hP : f (oldUPu K) = v₀ ^ 5 * pᵥ := exactOldUBaseToVDenseU_Pu K
  have hp : h₀ * (2 * (v₀ ^ 3 * g₀)) + 2 * (v₀ ^ 5 * pᵥ) =
      2 * v₀ ^ 4 * (p₀ + v₀ * q₀) := by
    have he := congrArg f (oldUH_cleared_polynomial K)
    simp only [map_add, map_mul, map_pow, map_ofNat, hG, hP, hV] at he
    exact he
  have hA : v₀ ^ 4 * a₀ + 2 * (v₀ ^ 3 * g₀) = v₀ ^ 3 * x₀ := by
    change v₀ ^ 4 * (u₀ * (x₀ - 2 * g₀)) + 2 * (v₀ ^ 3 * g₀) = _
    have hv : u₀ * v₀ = 1 := exactOldVDenseU_UV K
    calc
      _ = v₀ ^ 3 * ((u₀ * v₀) * (x₀ - 2 * g₀)) + 2 * (v₀ ^ 3 * g₀) := by ring
      _ = _ := by
        rw [hv, one_mul]
        ring
  change a₀ * h₀ + f (2 * (oldUP K + oldUV K * oldUQ K)) = 0
  simp only [map_mul, map_add, map_ofNat, hV]
  have ht : v₀ ^ 4 * (a₀ * h₀ + 2 * (p₀ + v₀ * q₀)) = v₀ ^ 4 * 0 := by
    calc
      _ = v₀ ^ 4 * a₀ * h₀ + 2 * v₀ ^ 4 * (p₀ + v₀ * q₀) := by ring
      _ = h₀ * (v₀ ^ 4 * a₀ + 2 * (v₀ ^ 3 * g₀)) + 2 * (v₀ ^ 5 * pᵥ) := by
        rw [← hp]
        ring
      _ = v₀ ^ 5 * (x₀ * y₀ + 2 * pᵥ) := by
        rw [hA, hH]
        ring
      _ = _ := by rw [exactOldVDenseU_rel K, mul_zero, mul_zero]
  exact ((exactOldVDenseU_V_isUnit K).pow 4).mul_left_cancel ht

private def exactOldURawToVDenseU : Polynomial (OldUBase K) →+* OldVDenseU K :=
  Polynomial.eval₂RingHom (exactOldUBaseToVDenseU K) (exactOldU_AOnVDenseU K)

private theorem exactOldURawToVDenseU_C (a : OldUBase K) :
    exactOldURawToVDenseU K (C a) = exactOldUBaseToVDenseU K a :=
  Polynomial.eval₂_C _ _

private theorem exactOldURawToVDenseU_X :
    exactOldURawToVDenseU K X = exactOldU_AOnVDenseU K :=
  Polynomial.eval₂_X _ _

private theorem exactOldURawToVDenseU_kills : oldUIdeal K ≤ RingHom.ker (exactOldURawToVDenseU K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = oldURelation K := Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simpa only [oldURelation, map_add, map_mul, exactOldURawToVDenseU_C, exactOldURawToVDenseU_X]
    using exactOldU_relationOnVDenseU K

def exactOldUToVDenseU : OldUChart K →+* OldVDenseU K :=
  Ideal.Quotient.lift (oldUIdeal K) (exactOldURawToVDenseU K)
    (fun _ h => RingHom.mem_ker.mp (exactOldURawToVDenseU_kills K h))

theorem exactOldUToVDenseU_C (a : OldUBase K) :
    exactOldUToVDenseU K (oldUCoeff K a) = exactOldUBaseToVDenseU K a :=
  exactOldURawToVDenseU_C K a

theorem exactOldUToVDenseU_A :
    exactOldUToVDenseU K (oldUA K) = exactOldU_AOnVDenseU K :=
  exactOldURawToVDenseU_X K

#print axioms exactOldU_relationOnVDenseU
#print axioms exactOldUToVDenseU_C
#print axioms exactOldUToVDenseU_A

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
