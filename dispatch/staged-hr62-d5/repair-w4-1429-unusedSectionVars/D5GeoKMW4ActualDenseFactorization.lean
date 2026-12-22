import D5GeoKMW4UniversalRatioGeneration
import Mathlib.Tactic.NormNum

/-!
The *old* universal v=1 base chart has x′y′+2 P_v=0. On its
D(P_v) the actual W4 graph reading is [y′:∏_{i>j}ℓ_i] on the
j-th original projective coordinate. We build that reading γ
independently, then prove its factorization through the given
candidate E4. All inverses are taken on this old universal dense
open, never in a special fiber. No injectivity of a localization,
global atlas, or base change of scheme-theoretic closure is assumed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OldVPoly := MvPolynomial Bool (Cartan K)
def oldVChartIdeal : Ideal (OldVPoly K) :=
  Ideal.span ({MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K)}
    : Set (OldVPoly K))
abbrev OldVChart := OldVPoly K ⧸ oldVChartIdeal K

-- Pin the existing quotient structures and standard ring self-action
-- used by addition in its Ore localization.
local instance oldVChartRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance oldVChartSelfModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance oldVChartSelfAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (oldVChartSelfModule K).toDistribMulAction

def oldVMk : OldVPoly K →+* OldVChart K := Ideal.Quotient.mk (oldVChartIdeal K)
def oldVCoeff : Cartan K →+* OldVChart K := (oldVMk K).comp MvPolynomial.C
def oldVX : OldVChart K := oldVMk K (MvPolynomial.X false)
def oldVY : OldVChart K := oldVMk K (MvPolynomial.X true)
def oldVProduct : OldVChart K := oldVCoeff K (vProduct K)

omit [CharZero K] in
private theorem oldV_relation :
    oldVX K * oldVY K + oldVCoeff K (2 * vProduct K) = 0 := by
  change oldVMk K (MvPolynomial.X false) * oldVMk K (MvPolynomial.X true) +
    oldVMk K (MvPolynomial.C (2 * vProduct K)) = 0
  rw [← map_mul, ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

abbrev OldVDense := Localization.Away (oldVProduct K)
def oldVOpen : OldVChart K →+* OldVDense K := algebraMap _ _
def gCoeff : Cartan K →+* OldVDense K := (oldVOpen K).comp (oldVCoeff K)
private def gK : K →+* OldVDense K := (gCoeff K).comp MvPolynomial.C
def gX : OldVDense K := oldVOpen K (oldVX K)
def gY : OldVDense K := oldVOpen K (oldVY K)
def gProd : OldVDense K := oldVOpen K (oldVProduct K)
private abbrev gL4 : OldVDense K := gCoeff K (ell K 3)
private abbrev gL5 : OldVDense K := gCoeff K (ell K 4)
private abbrev gHead : OldVDense K := gCoeff K (headProduct K)

omit [CharZero K] in
private theorem gProd_read : gProd K = gHead K * gL4 K * gL5 K := by
  change gCoeff K (headProduct K * ell K 3 * ell K 4) = _
  simp only [map_mul]

def gInvProd : OldVDense K :=
  IsLocalization.Away.invSelf (S := OldVDense K) (oldVProduct K)
omit [CharZero K] in
private theorem gProd_unit : gProd K * gInvProd K = 1 :=
  IsLocalization.Away.mul_invSelf (S := OldVDense K) (oldVProduct K)

private theorem g_rel : gX K * gY K + 2 * gProd K = 0 := by
  have h := congrArg (oldVOpen K) (oldV_relation K)
  rw [(oldVOpen K).map_add, (oldVOpen K).map_mul, (oldVOpen K).map_zero] at h
  change gX K * gY K + gCoeff K (2 * vProduct K) = 0 at h
  simpa only [map_mul, map_ofNat] using h
private theorem gXY : gX K * gY K = -(2 * gProd K) := by
  calc
    _ = gX K * gY K + 2 * gProd K - 2 * gProd K := by ring
    _ = _ := by rw [g_rel, zero_sub]

/-- The inverse of y′ on the universal dense open, read from x′y′=−2P_v. -/
def gInvY : OldVDense K :=
  gK K (-((2 : K)⁻¹)) * gX K * gInvProd K
theorem universal_w4_old_dense_y_unit : gY K * gInvY K = 1 := by
  have hK : (-((2 : K)⁻¹)) * (-(2 : K)) = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ (by norm_num : (2 : K) ≠ 0)]
  have hT : gK K (-((2 : K)⁻¹)) * (-(2 : OldVDense K)) = 1 := by
    simpa only [map_mul, map_neg, map_ofNat, map_one] using congrArg (gK K) hK
  calc
    _ = (gK K (-((2 : K)⁻¹)) * (gX K * gY K)) * gInvProd K := by
      change gY K * (gK K (-((2 : K)⁻¹)) * gX K * gInvProd K) = _
      ring
    _ = (gK K (-((2 : K)⁻¹)) * (-(2 : OldVDense K))) * (gProd K * gInvProd K) := by
      rw [gXY]
      ring
    _ = 1 := by rw [hT, gProd_unit, one_mul]

/-- ℓ₅⁻¹ on the same universal dense open, not on an entire pivot. -/
def gInvL5 : OldVDense K := (gHead K * gL4 K) * gInvProd K
theorem universal_w4_old_dense_l5_unit : gL5 K * gInvL5 K = 1 := by
  calc
    _ = gProd K * gInvProd K := by
      change gL5 K * ((gHead K * gL4 K) * gInvProd K) = _
      rw [gProd_read]
      ac_rfl
    _ = 1 := gProd_unit K

/-- Actual old ratios p₄=(ℓ₄ℓ₅)/y′, q₄=y′/ℓ₅ on D(P_v). -/
def gP : OldVDense K := gL4 K * gL5 K * gInvY K
def gQ : OldVDense K := gY K * gInvL5 K
private theorem gPQ : gP K * gQ K = gL4 K := by
  calc
    _ = gL4 K * (gL5 K * gInvL5 K) * (gY K * gInvY K) := by
      change (gL4 K * gL5 K * gInvY K) * (gY K * gInvL5 K) = _
      ac_rfl
    _ = _ := by simp only [universal_w4_old_dense_l5_unit, universal_w4_old_dense_y_unit, mul_one]

private theorem gX_recover :
    -(2 * gHead K * gP K) = gX K := by
  calc
    _ = -(2 * gProd K) * gInvY K := by
      change -(2 * gHead K * (gL4 K * gL5 K * gInvY K)) = _
      rw [gProd_read]
      ring
    _ = (gX K * gY K) * gInvY K := by rw [gXY]
    _ = _ := by rw [mul_assoc, universal_w4_old_dense_y_unit, mul_one]
private theorem gY_recover : gQ K * gL5 K = gY K := by
  have h : gInvL5 K * gL5 K = 1 :=
    (mul_comm _ _).trans (universal_w4_old_dense_l5_unit K)
  change (gY K * gInvL5 K) * gL5 K = _
  rw [mul_assoc, h, mul_one]

private def sigmaVar : Bool → OldVDense K
  | false => gP K
  | true => gQ K
private def sigmaRaw : PivotPoly K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (gCoeff K) (sigmaVar K)
omit [CharZero K] in
private theorem sigmaRaw_C (a : Cartan K) :
    sigmaRaw K (MvPolynomial.C a) = gCoeff K a := by
  simp only [sigmaRaw, MvPolynomial.eval₂Hom_C]
omit [CharZero K] in
private theorem sigmaRaw_X (j : Bool) :
    sigmaRaw K (MvPolynomial.X j) = sigmaVar K j := by
  simp only [sigmaRaw, MvPolynomial.eval₂Hom_X']

private theorem sigmaRaw_kills : pivotIdeal K ≤ RingHom.ker (sigmaRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K 3) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [(sigmaRaw K).map_mul, (sigmaRaw K).map_sub,
    sigmaRaw_C, sigmaRaw_X, sigmaVar, gPQ, sub_self]

def w4DenseSigma : E4 K →+* OldVDense K :=
  Ideal.Quotient.lift (pivotIdeal K) (sigmaRaw K)
    (fun _ h => RingHom.mem_ker.mp (sigmaRaw_kills K h))
private theorem w4DenseSigma_C (a : Cartan K) :
    w4DenseSigma K (eCoeff K a) = gCoeff K a := by
  simpa only [w4DenseSigma, eCoeff, RingHom.comp_apply, eMk, Ideal.Quotient.lift_mk]
    using sigmaRaw_C K a
private theorem w4DenseSigma_P : w4DenseSigma K (p4 K) = gP K := by
  simpa only [w4DenseSigma, p4, eMk, Ideal.Quotient.lift_mk, sigmaVar]
    using sigmaRaw_X K false
private theorem w4DenseSigma_Q : w4DenseSigma K (q4 K) = gQ K := by
  simpa only [w4DenseSigma, q4, eMk, Ideal.Quotient.lift_mk, sigmaVar]
    using sigmaRaw_X K true

/-- The literal K–M old-coordinate readings on the original dense graph:
ξ_j=v_j/u_j uses ∏_{i>j} ℓ_i / y′ for j<4, η₄=u₄/v₄ uses y′/ℓ₅. -/
def w4DenseGammaVar : OldVar → OldVDense K
  | .xPrime => gX K
  | .yPrime => gY K
  | .xi1 => gCoeff K (ell K 1) * gCoeff K (ell K 2) * gL4 K * gL5 K * gInvY K
  | .xi2 => gCoeff K (ell K 2) * gL4 K * gL5 K * gInvY K
  | .xi3 => gL4 K * gL5 K * gInvY K
  | .eta4 => gY K * gInvL5 K

private def gammaRaw : BPoly K →+* OldVDense K :=
  MvPolynomial.eval₂Hom (gCoeff K) (w4DenseGammaVar K)
omit [CharZero K] in
private theorem gammaRaw_C (a : Cartan K) :
    gammaRaw K (MvPolynomial.C a) = gCoeff K a := by
  simp only [gammaRaw, MvPolynomial.eval₂Hom_C]
omit [CharZero K] in
private theorem gammaRaw_X (j : OldVar) :
    gammaRaw K (MvPolynomial.X j) = w4DenseGammaVar K j := by
  simp only [gammaRaw, MvPolynomial.eval₂Hom_X']
private theorem gammaRaw_rel : gammaRaw K (ambientRel K) = 0 := by
  simp only [ambientRel, (gammaRaw K).map_add, (gammaRaw K).map_mul,
    gammaRaw_C, gammaRaw_X, w4DenseGammaVar, map_mul, map_ofNat]
  exact g_rel K
private theorem gammaRaw_kills : ambientIdeal K ≤ RingHom.ker (gammaRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = ambientRel K := Set.mem_singleton_iff.mp hz
  subst z
  exact RingHom.mem_ker.mpr (gammaRaw_rel K)

def w4ActualDenseGamma : B4 K →+* OldVDense K :=
  Ideal.Quotient.lift (ambientIdeal K) (gammaRaw K)
    (fun _ h => RingHom.mem_ker.mp (gammaRaw_kills K h))
private theorem w4ActualDenseGamma_C (a : Cartan K) :
    w4ActualDenseGamma K (bCoeff K a) = gCoeff K a := by
  simpa only [w4ActualDenseGamma, bCoeff, RingHom.comp_apply, bMk, Ideal.Quotient.lift_mk]
    using gammaRaw_C K a
private theorem w4ActualDenseGamma_X (j : OldVar) :
    w4ActualDenseGamma K (bVar K j) = w4DenseGammaVar K j := by
  simpa only [w4ActualDenseGamma, bVar, bMk, Ideal.Quotient.lift_mk] using gammaRaw_X K j

theorem universal_w4_actual_dense_factorization :
    w4ActualDenseGamma K = (w4DenseSigma K).comp (ambientToE4 K) := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4ActualDenseGamma K (bCoeff K a) =
      w4DenseSigma K (ambientToE4 K (bCoeff K a))
    rw [w4ActualDenseGamma_C, universal_w4_read_coeff, w4DenseSigma_C]
  · intro j
    change w4ActualDenseGamma K (bVar K j) = w4DenseSigma K (ambientToE4 K (bVar K j))
    rw [w4ActualDenseGamma_X, universal_w4_read_ratio]
    cases j
    · simp only [w4DenseGammaVar, ratioValue, (w4DenseSigma K).map_neg,
        (w4DenseSigma K).map_mul, map_ofNat, w4DenseSigma_C, w4DenseSigma_P]
      exact (gX_recover K).symm
    · simp only [w4DenseGammaVar, ratioValue, (w4DenseSigma K).map_mul,
        w4DenseSigma_C, w4DenseSigma_Q]
      exact (gY_recover K).symm
    · simp only [w4DenseGammaVar, ratioValue, (w4DenseSigma K).map_mul,
        w4DenseSigma_C, w4DenseSigma_P, gP]
      ring
    · simp only [w4DenseGammaVar, ratioValue, (w4DenseSigma K).map_mul,
        w4DenseSigma_C, w4DenseSigma_P, gP]
      ring
    · simp only [w4DenseGammaVar, ratioValue, w4DenseSigma_P, gP]
    · simp only [w4DenseGammaVar, ratioValue, w4DenseSigma_Q, gQ]

/-- The genuine old-coordinate dense reading kills the candidate's kernel.
The other inclusion is deliberately not asserted in this module. -/
theorem universal_w4_kernel_le_actual_dense :
    RingHom.ker (ambientToE4 K) ≤ RingHom.ker (w4ActualDenseGamma K) := by
  rw [universal_w4_actual_dense_factorization K]
  intro z hz
  apply RingHom.mem_ker.mpr
  change w4DenseSigma K (ambientToE4 K z) = 0
  rw [RingHom.mem_ker.mp hz, map_zero]

#print axioms universal_w4_old_dense_y_unit
#print axioms universal_w4_old_dense_l5_unit
#print axioms w4DenseSigma
#print axioms w4ActualDenseGamma
#print axioms universal_w4_actual_dense_factorization
#print axioms universal_w4_kernel_le_actual_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
