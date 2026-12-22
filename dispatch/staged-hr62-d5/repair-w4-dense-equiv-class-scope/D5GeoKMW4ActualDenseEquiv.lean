import D5GeoKMW4ActualDenseFactorization

/-! Identify the two actual universal affine presentations on D(P_v).
Neither localization injectivity nor same-X_c chart realization is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K]

local instance cmpE4Ring : CommRing (E4 K) := Ideal.Quotient.commRing (pivotIdeal K)
local instance cmpE4Module : Module (E4 K) (E4 K) :=
  @Semiring.toModule (E4 K) (Ideal.Quotient.semiring (pivotIdeal K))
local instance cmpE4Act : DistribMulAction (E4 K) (E4 K) :=
  (cmpE4Module K).toDistribMulAction
local instance cmpOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance cmpOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance cmpOldAct : DistribMulAction (OldVChart K) (OldVChart K) :=
  (cmpOldModule K).toDistribMulAction

def w4EOpen : E4 K →+* E4Dense K := algebraMap _ _

private def cmpSigmaVar : Bool → OldVDense K
  | false => gP K
  | true => gQ K
private theorem cmpSigma_C [CharZero K] (a : Cartan K) : w4DenseSigma K (eCoeff K a) = gCoeff K a := by
  change MvPolynomial.eval₂Hom (gCoeff K) (cmpSigmaVar K) (MvPolynomial.C a) = _
  simp only [MvPolynomial.eval₂Hom_C]
private theorem cmpSigma_P [CharZero K] : w4DenseSigma K (p4 K) = gP K := by
  change MvPolynomial.eval₂Hom (gCoeff K) (cmpSigmaVar K) (MvPolynomial.X false) = _
  simp only [MvPolynomial.eval₂Hom_X', cmpSigmaVar]
private theorem cmpSigma_Q [CharZero K] : w4DenseSigma K (q4 K) = gQ K := by
  change MvPolynomial.eval₂Hom (gCoeff K) (cmpSigmaVar K) (MvPolynomial.X true) = _
  simp only [MvPolynomial.eval₂Hom_X', cmpSigmaVar]
private theorem cmpGamma_X (j : OldVar) : w4ActualDenseGamma K (bVar K j) = w4DenseGammaVar K j := by
  change MvPolynomial.eval₂Hom (gCoeff K) (w4DenseGammaVar K) (MvPolynomial.X j) = _
  simp only [MvPolynomial.eval₂Hom_X']

private theorem cmpSigma_ratio [CharZero K] (j : OldVar) :
    w4DenseSigma K (ratioValue K j) = w4DenseGammaVar K j := by
  have h := congrArg (fun f : B4 K →+* OldVDense K => f (bVar K j))
    (universal_w4_actual_dense_factorization K)
  change w4ActualDenseGamma K (bVar K j) =
    w4DenseSigma K (ambientToE4 K (bVar K j)) at h
  rw [universal_w4_read_ratio] at h
  exact h.symm.trans (cmpGamma_X K j)

private theorem cmpSigma_unit [CharZero K] : IsUnit (w4DenseSigma K (eCoeff K (vProduct K))) := by
  rw [cmpSigma_C]
  exact IsLocalization.Away.algebraMap_isUnit (S := OldVDense K) (oldVProduct K)

/-- E4[P_v⁻¹] → the old universal x′/y′ chart localized at the same P_v. -/
def w4DenseToOld [CharZero K] : E4Dense K →+* OldVDense K :=
  IsLocalization.Away.lift (S := E4Dense K) (g := w4DenseSigma K)
    (eCoeff K (vProduct K)) (cmpSigma_unit K)
private theorem w4DenseToOld_read [CharZero K] (a : E4 K) :
    w4DenseToOld K (w4EOpen K a) = w4DenseSigma K a :=
  IsLocalization.Away.lift_eq (S := E4Dense K) (g := w4DenseSigma K)
    (eCoeff K (vProduct K)) (cmpSigma_unit K) a

private def cmpOldVar : Bool → E4 K
  | false => ratioValue K OldVar.xPrime
  | true => ratioValue K OldVar.yPrime
private def cmpOldRaw : OldVPoly K →+* E4 K :=
  MvPolynomial.eval₂Hom (eCoeff K) (cmpOldVar K)
private theorem cmpOldRaw_C (a : Cartan K) :
    cmpOldRaw K (MvPolynomial.C a) = eCoeff K a := by
  simp only [cmpOldRaw, MvPolynomial.eval₂Hom_C]
private theorem cmpOldRaw_X (j : Bool) :
    cmpOldRaw K (MvPolynomial.X j) = cmpOldVar K j := by
  simp only [cmpOldRaw, MvPolynomial.eval₂Hom_X']
private theorem cmpOldRaw_kills : oldVChartIdeal K ≤ RingHom.ker (cmpOldRaw K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [(cmpOldRaw K).map_add, (cmpOldRaw K).map_mul, cmpOldRaw_C, cmpOldRaw_X,
    cmpOldVar, ratioValue, vProduct, map_mul, map_ofNat]
  calc
    _ = 2 * eCoeff K (headProduct K) * (eCoeff K (ell K 3) - p4 K * q4 K) *
        eCoeff K (ell K 4) := by ring
    _ = 0 := by rw [universal_w4_pq, sub_self, mul_zero, zero_mul]

private def cmpOldToE4 : OldVChart K →+* E4 K :=
  Ideal.Quotient.lift (oldVChartIdeal K) (cmpOldRaw K)
    (fun _ h => RingHom.mem_ker.mp (cmpOldRaw_kills K h))
private theorem cmpOldToE4_C (a : Cartan K) :
    cmpOldToE4 K (oldVCoeff K a) = eCoeff K a := by
  simpa only [cmpOldToE4, oldVCoeff, RingHom.comp_apply, oldVMk, Ideal.Quotient.lift_mk]
    using cmpOldRaw_C K a
private theorem cmpOldToE4_X : cmpOldToE4 K (oldVX K) = ratioValue K OldVar.xPrime := by
  simpa only [cmpOldToE4, oldVX, oldVMk, Ideal.Quotient.lift_mk, cmpOldVar]
    using cmpOldRaw_X K false
private theorem cmpOldToE4_Y : cmpOldToE4 K (oldVY K) = ratioValue K OldVar.yPrime := by
  simpa only [cmpOldToE4, oldVY, oldVMk, Ideal.Quotient.lift_mk, cmpOldVar]
    using cmpOldRaw_X K true

private def cmpOldToE4Map : OldVChart K →+* E4Dense K :=
  (w4EOpen K).comp (cmpOldToE4 K)
private theorem cmpOldToE4_unit : IsUnit (cmpOldToE4Map K (oldVProduct K)) := by
  change IsUnit (w4EOpen K (cmpOldToE4 K (oldVCoeff K (vProduct K))))
  rw [cmpOldToE4_C]
  exact IsLocalization.Away.algebraMap_isUnit (S := E4Dense K) (eCoeff K (vProduct K))

/-- Old localized chart → E4[P_v⁻¹], extending the original x′/y′ readings. -/
def w4OldToDense : OldVDense K →+* E4Dense K :=
  IsLocalization.Away.lift (S := OldVDense K) (g := cmpOldToE4Map K)
    (oldVProduct K) (cmpOldToE4_unit K)
private theorem w4OldToDense_read (a : OldVChart K) :
    w4OldToDense K (oldVOpen K a) = w4EOpen K (cmpOldToE4 K a) :=
  IsLocalization.Away.lift_eq (S := OldVDense K) (g := cmpOldToE4Map K)
    (oldVProduct K) (cmpOldToE4_unit K) a
private theorem w4OldToDense_C (a : Cartan K) :
    w4OldToDense K (gCoeff K a) = w4EOpen K (eCoeff K a) :=
  (w4OldToDense_read K (oldVCoeff K a)).trans (congrArg (w4EOpen K) (cmpOldToE4_C K a))
private theorem w4OldToDense_X :
    w4OldToDense K (gX K) = w4EOpen K (ratioValue K OldVar.xPrime) :=
  (w4OldToDense_read K (oldVX K)).trans (congrArg (w4EOpen K) (cmpOldToE4_X K))
private theorem w4OldToDense_Y :
    w4OldToDense K (gY K) = w4EOpen K (ratioValue K OldVar.yPrime) :=
  (w4OldToDense_read K (oldVY K)).trans (congrArg (w4EOpen K) (cmpOldToE4_Y K))

theorem universal_w4_dense_to_old_after_back [CharZero K] :
    (w4DenseToOld K).comp (w4OldToDense K) = RingHom.id (OldVDense K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (oldVProduct K))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4DenseToOld K (w4OldToDense K (gCoeff K a)) = gCoeff K a
    rw [w4OldToDense_C, w4DenseToOld_read, cmpSigma_C]
  · intro j
    cases j
    · change w4DenseToOld K (w4OldToDense K (gX K)) = gX K
      rw [w4OldToDense_X, w4DenseToOld_read]
      exact cmpSigma_ratio K OldVar.xPrime
    · change w4DenseToOld K (w4OldToDense K (gY K)) = gY K
      rw [w4OldToDense_Y, w4DenseToOld_read]
      exact cmpSigma_ratio K OldVar.yPrime

private abbrev eP : E4Dense K := w4EOpen K (p4 K)
private abbrev eQ : E4Dense K := w4EOpen K (q4 K)
private abbrev eL4 : E4Dense K := w4EOpen K (eCoeff K (ell K 3))
private abbrev eL5 : E4Dense K := w4EOpen K (eCoeff K (ell K 4))
private abbrev dL4 : OldVDense K := gCoeff K (ell K 3)
private abbrev dL5 : OldVDense K := gCoeff K (ell K 4)

private theorem cmpPQ : eP K * eQ K = eL4 K := by
  change w4EOpen K (p4 K) * w4EOpen K (q4 K) = w4EOpen K (eCoeff K (ell K 3))
  rw [← (w4EOpen K).map_mul, universal_w4_pq]
private theorem cmpBackY : w4OldToDense K (gY K) = eQ K * eL5 K := by
  rw [w4OldToDense_Y]
  exact (w4EOpen K).map_mul _ _

private theorem cmpDense_cancel {R : Type u} [CommRing R] (x y z zi : R)
    (hz : z * zi = 1) (h : x * z = y * z) : x = y := by
  calc
    x = (x * z) * zi := by rw [mul_assoc, hz, mul_one]
    _ = (y * z) * zi := by rw [h]
    _ = y := by rw [mul_assoc, hz, mul_one]

private theorem cmpBackP [CharZero K] : w4OldToDense K (gP K) = eP K := by
  have hy : w4OldToDense K (gY K) * w4OldToDense K (gInvY K) = 1 := by
    simpa only [map_mul, map_one] using congrArg (w4OldToDense K) (universal_w4_old_dense_y_unit K)
  have hp : gP K * gY K = dL4 K * dL5 K := by
    calc
      _ = (dL4 K * dL5 K) * (gY K * gInvY K) := by
        change (dL4 K * dL5 K * gInvY K) * gY K = _
        ac_rfl
      _ = _ := by rw [universal_w4_old_dense_y_unit, mul_one]
  apply cmpDense_cancel _ _ _ _ hy
  calc
    _ = w4OldToDense K (gP K * gY K) := ((w4OldToDense K).map_mul _ _).symm
    _ = w4OldToDense K (dL4 K * dL5 K) := congrArg (w4OldToDense K) hp
    _ = eL4 K * eL5 K := by rw [(w4OldToDense K).map_mul, w4OldToDense_C, w4OldToDense_C]
    _ = _ := by rw [cmpBackY, ← mul_assoc, cmpPQ]

private theorem cmpBackQ : w4OldToDense K (gQ K) = eQ K := by
  have hl : w4OldToDense K (dL5 K) * w4OldToDense K (gInvL5 K) = 1 := by
    simpa only [map_mul, map_one] using congrArg (w4OldToDense K) (universal_w4_old_dense_l5_unit K)
  have hq : gQ K * dL5 K = gY K := by
    have h : gInvL5 K * dL5 K = 1 :=
      (mul_comm _ _).trans (universal_w4_old_dense_l5_unit K)
    change (gY K * gInvL5 K) * dL5 K = _
    rw [mul_assoc, h, mul_one]
  apply cmpDense_cancel _ _ _ _ hl
  calc
    _ = w4OldToDense K (gQ K * dL5 K) := ((w4OldToDense K).map_mul _ _).symm
    _ = w4OldToDense K (gY K) := congrArg (w4OldToDense K) hq
    _ = _ := by rw [cmpBackY, w4OldToDense_C]

theorem universal_w4_old_to_dense_after_back [CharZero K] :
    (w4OldToDense K).comp (w4DenseToOld K) = RingHom.id (E4Dense K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (eCoeff K (vProduct K)))
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change w4OldToDense K (w4DenseToOld K (w4EOpen K (eCoeff K a))) = w4EOpen K (eCoeff K a)
    rw [w4DenseToOld_read, cmpSigma_C, w4OldToDense_C]
  · intro j
    cases j
    · change w4OldToDense K (w4DenseToOld K (eP K)) = eP K
      rw [w4DenseToOld_read, cmpSigma_P, cmpBackP]
    · change w4OldToDense K (w4DenseToOld K (eQ K)) = eQ K
      rw [w4DenseToOld_read, cmpSigma_Q, cmpBackQ]

def universal_w4_actual_dense_equiv [CharZero K] : E4Dense K ≃+* OldVDense K :=
  RingEquiv.ofRingHom (w4DenseToOld K) (w4OldToDense K)
    (universal_w4_dense_to_old_after_back K) (universal_w4_old_to_dense_after_back K)

#print axioms w4DenseToOld
#print axioms w4OldToDense
#print axioms universal_w4_dense_to_old_after_back
#print axioms universal_w4_old_to_dense_after_back
#print axioms universal_w4_actual_dense_equiv

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
