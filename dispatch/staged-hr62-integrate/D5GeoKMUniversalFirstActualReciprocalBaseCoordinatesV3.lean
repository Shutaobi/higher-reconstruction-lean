import D5GeoKMUniversalFirstActualVCutForward
import D5GeoKMUniversalSixthActualReciprocalMaps

/-!
The entire original first product over the actual common open has the
same marked hypersurface coordinates on its u- and v-affine realizations.
The only change of an ambient generator is the first projective ratio,
which is inverted. This compares literal marked coordinates, not merely
abstractly isomorphic rings. The global graph immersion and the
completed base comparison are separate.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def firstVOrigCommonChartRead : OldVChart K →+* OldVDenseU K :=
  (exactOldVDenseURead K).comp (oldVOpen K)

private def firstVOrigCommonBase : OldUBase K →+* OldVDenseU K :=
  (firstVOrigCommonChartRead K).comp (firstVBaseToOldV K)

private theorem firstVOrigCommonBase_U :
    firstVOrigCommonBase K (oldUV K) = exactOldVDenseU_U K := by
  change firstVOrigCommonChartRead K (firstVBaseToOldV K (oldUV K)) =
    firstVOrigCommonChartRead K (originalOldVU K)
  exact congrArg (firstVOrigCommonChartRead K) (firstVBase_read_U K)

private theorem firstVOrigCommonBase_Z :
    firstVOrigCommonBase K (oldUZ K) = exactOldVDenseU_Z K := by
  let f := firstVOrigCommonChartRead K
  calc
    _ = f (originalOldVZ K) := congrArg f (firstVBase_read_Z K)
    _ = _ := by
      change f (oldVY K - originalOldVU K ^ 2) = f (oldVY K) - f (originalOldVU K) ^ 2
      simp only [map_sub, map_pow]

private theorem firstVOrigCommonBase_root (j : Fin 5) :
    firstVOrigCommonBase K (oldURoot K j) = exactOldVDenseUCartan K (MvPolynomial.X (some j)) := by
  change firstVOrigCommonChartRead K (firstVBaseToOldV K (oldURoot K j)) =
    firstVOrigCommonChartRead K (oldVCoeff K (MvPolynomial.X (some j)))
  exact congrArg (firstVOrigCommonChartRead K) (firstVBase_read_root K j)

private theorem firstVOrigCommonBase_sigma (n : ℕ) :
    firstVOrigCommonBase K (oldUSigma K n) = exactOldUBaseToVDenseU K (oldUSigma K n) := by
  simp only [oldUSigma, map_sum, map_prod]
  apply Finset.sum_congr rfl
  intro J _
  apply Finset.prod_congr rfl
  intro j _
  exact (firstVOrigCommonBase_root K j).trans (exactOldUBaseToVDenseU_root K j).symm

/-- P involves only Z and the old marked roots. The first projective
ratio itself is reciprocal, so there is intentionally no equality
of the two scalar-base reads on the entire OldUBase. -/
private theorem firstVOrigCommonBase_P :
    firstVOrigCommonBase K (oldUP K) = exactOldUBaseToVDenseU K (oldUP K) := by
  let f := firstVOrigCommonBase K
  let g := exactOldUBaseToVDenseU K
  let z := oldUZ K
  let a := oldUSigma K 2
  let b := oldUSigma K 4
  have hz : f z = g z := (firstVOrigCommonBase_Z K).trans (exactOldUBaseToVDenseU_Z K).symm
  have ha : f a = g a := firstVOrigCommonBase_sigma K 2
  have hb : f b = g b := firstVOrigCommonBase_sigma K 4
  have hform (F : OldUBase K →+* OldVDenseU K) :
      F (z ^ 2 - a * z + b) = F z ^ 2 - F a * F z + F b := by
    exact (F.map_add (z ^ 2 - a * z) b).trans
      (congrArg (fun d => d + F b)
        ((map_sub F (z ^ 2) (a * z)).trans
          (congrArg₂ (fun x y => x - y) (map_pow F z 2) (F.map_mul a z))))
  change f (z ^ 2 - a * z + b) = g (z ^ 2 - a * z + b)
  rw [hform f, hform g, hz, ha, hb]

private theorem firstVOrigCommonBase_S :
    firstVOrigCommonBase K (oldUS K) = exactOldUBaseToVDenseU K (oldUS K) := by
  simp only [oldUS, map_sub, map_mul, firstVOrigCommonBase_Z,
    exactOldUBaseToVDenseU_Z, firstVOrigCommonBase_sigma]

private theorem firstVOrigCommonBase_G :
    firstVOrigCommonBase K (firstVParamG K) = exactOldVDenseU_G K := by
  simp only [firstVParamG, exactOldVDenseU_G, exactOldVDenseU_Sigma, map_sub,
    map_mul, map_add, map_pow, firstVOrigCommonBase_U, firstVOrigCommonBase_Z,
    firstVOrigCommonBase_sigma]

private theorem firstVOrigCommonChart_B :
    firstVOrigCommonChartRead K (originalOldVB K) =
      exactOldVDenseU_X K - 2 * exactOldVDenseU_G K := by
  let f := firstVOrigCommonChartRead K
  have hG : f (originalOldVG K) = exactOldVDenseU_G K :=
    (congrArg f (firstVBase_read_G K)).symm.trans (firstVOrigCommonBase_G K)
  change f (oldVX K - 2 * originalOldVG K) = f (oldVX K) - 2 * exactOldVDenseU_G K
  simp only [map_sub, map_mul, map_ofNat, hG]

private theorem firstUOrigCommon_coeff (x : OldUBase K) :
    exactSixthVToOldVDenseU K (universalSixthChartRead K (oldUCoeff K x)) =
      exactOldUBaseToVDenseU K x :=
  exactSixthVToOldVDenseU_base K x

/-- The actual original first u=1 and v=1 coordinates satisfy A = U B on
their common open, not a rescaled comparison of primed residual variables. -/
theorem firstUOrigCommon_chart_A :
    exactSixthVToOldVDenseU K (universalSixthChartRead K (oldUA K)) =
      exactOldVDenseU_U K * firstVOrigCommonChartRead K (originalOldVB K) := by
  calc
    _ = exactOldU_AOnVDenseU K :=
      (exactSixthVToOldVDenseU_chart K (oldUA K)).trans (exactOldUToVDenseU_A K)
    _ = _ := by rw [exactOldU_AOnVDenseU, firstVOrigCommonChart_B]

def firstOriginalUCommon : FirstUProduct K →+* OldVDenseU K :=
  (exactSixthVToOldVDenseU K).comp ((universalSixthChartRead K).comp (firstURawToChart K))

def firstOriginalVCommon : FirstUProduct K →+* OldVDenseU K :=
  (firstVOrigCommonChartRead K).comp (firstVRawToOldV K)

private theorem firstOriginalUCommon_C (x : OldUBase K) :
    firstOriginalUCommon K (MvPolynomial.C x) = exactOldUBaseToVDenseU K x :=
  (congrArg (fun a => exactSixthVToOldVDenseU K (universalSixthChartRead K a))
    (firstURawToChart_C K x)).trans (firstUOrigCommon_coeff K x)

private theorem firstOriginalVCommon_C (x : OldUBase K) :
    firstOriginalVCommon K (MvPolynomial.C x) = firstVOrigCommonBase K x :=
  congrArg (firstVOrigCommonChartRead K) (firstVRawToOldV_C K x)

/-- The original unprimed X̂ has the same reading in both charts. -/
theorem firstOriginalCommon_X :
    firstOriginalUCommon K (firstUProdX K) = firstOriginalVCommon K (firstUProdX K) := by
  change exactSixthVToOldVDenseU K (universalSixthChartRead K (firstURawToChart K (firstUProdX K))) =
    firstVOrigCommonChartRead K (firstVRawToOldV K (firstUProdX K))
  simp only [firstURawToChart_X, firstVRawToOldV_X, map_add, map_mul,
    firstUOrigCommon_chart_A, firstUOrigCommon_coeff]
  change exactOldVDenseU_U K * firstVOrigCommonChartRead K (originalOldVB K) +
      exactOldUBaseToVDenseU K (oldUP K) =
    exactOldVDenseU_U K * firstVOrigCommonChartRead K (originalOldVB K) +
      firstVOrigCommonBase K (oldUP K)
  rw [firstVOrigCommonBase_P]

/-- The original unprimed Ŷ has the same reading in both charts. -/
theorem firstOriginalCommon_Y :
    firstOriginalUCommon K (firstUProdY K) = firstOriginalVCommon K (firstUProdY K) := by
  change exactSixthVToOldVDenseU K (universalSixthChartRead K (firstURawToChart K (firstUProdY K))) =
    firstVOrigCommonChartRead K (firstVRawToOldV K (firstUProdY K))
  simp only [firstURawToChart_Y, firstVRawToOldV_Y, map_add, map_mul,
    firstUOrigCommon_chart_A, firstUOrigCommon_coeff, exactOldUBaseToVDenseU_V]
  change exactOldVDenseU_V K * (exactOldVDenseU_U K * firstVOrigCommonChartRead K (originalOldVB K)) +
      exactOldUBaseToVDenseU K (oldUS K) =
    firstVOrigCommonChartRead K (originalOldVB K) + firstVOrigCommonBase K (oldUS K)
  have hVU : exactOldVDenseU_V K * exactOldVDenseU_U K = 1 :=
    (mul_comm _ _).trans (exactOldVDenseU_UV K)
  rw [firstVOrigCommonBase_S, ← mul_assoc, hVU, one_mul]

theorem firstOriginalCommon_Z :
    firstOriginalUCommon K (MvPolynomial.C (oldUZ K)) =
      firstOriginalVCommon K (MvPolynomial.C (oldUZ K)) :=
  ((firstOriginalUCommon_C K _).trans (exactOldUBaseToVDenseU_Z K)).trans
    (((firstOriginalVCommon_C K _).trans (firstVOrigCommonBase_Z K)).symm)

theorem firstOriginalCommon_root (j : Fin 5) :
    firstOriginalUCommon K (MvPolynomial.C (oldURoot K j)) =
      firstOriginalVCommon K (MvPolynomial.C (oldURoot K j)) :=
  ((firstOriginalUCommon_C K _).trans (exactOldUBaseToVDenseU_root K j)).trans
    (((firstOriginalVCommon_C K _).trans (firstVOrigCommonBase_root K j)).symm)

theorem firstOriginalCommon_UV :
    firstOriginalVCommon K (MvPolynomial.C (oldUV K)) *
      firstOriginalUCommon K (MvPolynomial.C (oldUV K)) = 1 := by
  rw [firstOriginalVCommon_C, firstOriginalUCommon_C, firstVOrigCommonBase_U,
    exactOldUBaseToVDenseU_V, exactOldVDenseU_UV]

#print axioms firstUOrigCommon_chart_A
#print axioms firstOriginalCommon_X
#print axioms firstOriginalCommon_Y
#print axioms firstOriginalCommon_Z
#print axioms firstOriginalCommon_root
#print axioms firstOriginalCommon_UV

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
