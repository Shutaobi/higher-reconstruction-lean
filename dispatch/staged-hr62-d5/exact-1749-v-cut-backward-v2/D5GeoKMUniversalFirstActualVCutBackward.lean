import D5GeoKMUniversalFirstActualVCutForward

/-! The reverse arrow from the existing old universal v-chart to the
literal first v=1 product cut. It gives back the same marked base and
the exact corrected X',Y', not a generic isomorphic quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

def firstVCutCoeff : OldUBase K →+* FirstVProductCut K :=
  (firstVProductCutRead K).comp MvPolynomial.C
def firstVCutB : FirstVProductCut K := firstVProductCutRead K (firstUProdB K)

theorem firstVCut_A_read :
    firstVProductCutRead K (firstUProdA K) = firstVCutCoeff K (oldUV K) * firstVCutB K := by
  apply sub_eq_zero.mp
  change firstVProductCutRead K (firstUProdA K) -
    firstVProductCutRead K (MvPolynomial.C (oldUV K)) * firstVProductCutRead K (firstUProdB K) = 0
  rw [← map_mul, ← map_sub]
  have ha : firstVProdWireA K ∈ firstVProdWireIdeal K := Ideal.subset_span (by simp)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

theorem firstVCut_X_read :
    firstVProductCutRead K (firstUProdX K) =
      firstVCutCoeff K (oldUV K) * firstVCutB K + firstVCutCoeff K (oldUP K) := by
  rw [← firstVCut_A_read]
  change firstVProductCutRead K (firstUProdX K) =
    firstVProductCutRead K (firstUProdX K - MvPolynomial.C (oldUP K)) +
      firstVProductCutRead K (MvPolynomial.C (oldUP K))
  rw [map_sub, sub_add_cancel]

theorem firstVCut_Y_read :
    firstVProductCutRead K (firstUProdY K) = firstVCutB K + firstVCutCoeff K (oldUS K) := by
  change firstVProductCutRead K (firstUProdY K) =
    firstVProductCutRead K (firstUProdY K - MvPolynomial.C (oldUS K)) +
      firstVProductCutRead K (MvPolynomial.C (oldUS K))
  rw [map_sub, sub_add_cancel]

private theorem firstVCut_innerC_read :
    firstVProductCutRead K (firstUProdC K) =
      firstVCutCoeff K (oldUV K) * firstVCutB K + 2 * firstVCutCoeff K (oldUP K) := by
  rw [firstUProdC, map_add, firstVCut_X_read]
  change firstVCutCoeff K (oldUV K) * firstVCutB K + firstVCutCoeff K (oldUP K) +
    firstVCutCoeff K (oldUP K) = _
  ring

private theorem firstVCut_D_read :
    firstVProductCutRead K (firstUProdD K) =
      firstVCutCoeff K (oldUZ K) * firstVCutB K + 2 * firstVCutCoeff K (oldUQ K) := by
  let f := firstVCutCoeff K
  let b := firstVCutB K
  change firstVProductCutRead K (firstUProdD K) = f (oldUZ K) * b + 2 * f (oldUQ K)
  calc
    _ = f (oldUZ K) * (firstVProductCutRead K (firstUProdY K) + f (oldUS K)) +
        f (2 * oldUSigma K 5) := by
      change firstVProductCutRead K (firstUProdD K) =
        firstVProductCutRead K (MvPolynomial.C (oldUZ K)) *
          (firstVProductCutRead K (firstUProdY K) + firstVProductCutRead K (MvPolynomial.C (oldUS K))) +
            firstVProductCutRead K (MvPolynomial.C (2 * oldUSigma K 5))
      simp only [firstUProdD, map_mul, map_add]
    _ = _ := by
      rw [firstVCut_Y_read, oldUQ_original]
      simp only [map_add, map_mul, map_ofNat]
      ring

def firstVCutXPrime : FirstVProductCut K := firstVCutB K + 2 * firstVCutCoeff K (firstVParamG K)
def firstVCutYPrime : FirstVProductCut K := firstVCutCoeff K (oldUZ K + oldUV K ^ 2)

private theorem firstVCut_read_normalized_monic :
    firstVCutXPrime K * firstVCutYPrime K + 2 * firstVCutCoeff K (firstVParamProduct K) = 0 := by
  let f := firstVCutCoeff K
  let z := f (oldUZ K)
  let u₀ := f (oldUV K)
  let b := firstVCutB K
  let g := f (firstVParamG K)
  let p := f (oldUP K)
  let q := f (oldUQ K)
  let pv := f (firstVParamProduct K)
  have hMonic : pv = u₀ * p + q - (z + u₀ ^ 2) * g := by
    have h := congrArg f (firstVParamProduct_monic K)
    simpa only [map_add, map_sub, map_mul, map_pow] using h
  have hWire : u₀ * (u₀ * b + 2 * p) + (z * b + 2 * q) = 0 := by
    have h : firstVProductCutRead K (firstVProdWireD K) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [firstVProdWireD, map_add, map_mul, firstVCut_innerC_read, firstVCut_D_read] at h
    exact h
  rw [firstVCutXPrime, firstVCutYPrime, map_add, map_pow]
  change (b + 2 * g) * (z + u₀ ^ 2) + 2 * pv = 0
  calc
    _ = u₀ * (u₀ * b + 2 * p) + (z * b + 2 * q) := by
      rw [hMonic]
      ring
    _ = 0 := hWire

private def firstVCutCartanVar : Option (Fin 5) → FirstVProductCut K
  | none => firstVCutCoeff K (oldUV K)
  | some j => firstVCutCoeff K (oldURoot K j)

def firstVCutCartanRead : Cartan K →+* FirstVProductCut K :=
  MvPolynomial.eval₂Hom ((firstVCutCoeff K).comp MvPolynomial.C) (firstVCutCartanVar K)

theorem firstVCutCartanRead_U :
    firstVCutCartanRead K (MvPolynomial.X none) = firstVCutCoeff K (oldUV K) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem firstVCutCartanRead_root (j : Fin 5) :
    firstVCutCartanRead K (MvPolynomial.X (some j)) = firstVCutCoeff K (oldURoot K j) :=
  MvPolynomial.eval₂Hom_X' _ _ _
theorem firstVCutCartanRead_C (a : K) :
    firstVCutCartanRead K (MvPolynomial.C a) = firstVCutCoeff K (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C _ _ _

private theorem firstVCutCartanRead_Pv :
    firstVCutCartanRead K (vProduct K) = firstVCutCoeff K (firstVParamProduct K) := by
  rw [vProduct, headProduct, firstVParamProduct, map_prod, Fin.prod_univ_five]
  simp only [ell, map_add, map_mul, firstVCutCartanRead_U, firstVCutCartanRead_root]
  ring

private def oldVToFirstVCutVar : Bool → FirstVProductCut K
  | false => firstVCutXPrime K
  | true => firstVCutYPrime K
private def oldVRawToFirstVCut : OldVPoly K →+* FirstVProductCut K :=
  MvPolynomial.eval₂Hom (firstVCutCartanRead K) (oldVToFirstVCutVar K)

private theorem oldVRawToFirstVCut_C (a : Cartan K) :
    oldVRawToFirstVCut K (MvPolynomial.C a) = firstVCutCartanRead K a :=
  MvPolynomial.eval₂Hom_C _ _ _
private theorem oldVRawToFirstVCut_X (j : Bool) :
    oldVRawToFirstVCut K (MvPolynomial.X j) = oldVToFirstVCutVar K j :=
  MvPolynomial.eval₂Hom_X' _ _ _

private theorem oldVRawToFirstVCut_kills : oldVChartIdeal K ≤ RingHom.ker (oldVRawToFirstVCut K) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  simp only [map_mul, map_add, map_ofNat, oldVRawToFirstVCut_C, oldVRawToFirstVCut_X,
    oldVToFirstVCutVar, firstVCutCartanRead_Pv]
  exact firstVCut_read_normalized_monic K

def oldVChartToFirstVCut : OldVChart K →+* FirstVProductCut K :=
  Ideal.Quotient.lift (oldVChartIdeal K) (oldVRawToFirstVCut K)
    (fun _ h => RingHom.mem_ker.mp (oldVRawToFirstVCut_kills K h))

theorem oldVChartToFirstVCut_C (a : Cartan K) :
    oldVChartToFirstVCut K (oldVCoeff K a) = firstVCutCartanRead K a := oldVRawToFirstVCut_C K a
theorem oldVChartToFirstVCut_X :
    oldVChartToFirstVCut K (oldVX K) = firstVCutXPrime K := oldVRawToFirstVCut_X K false
theorem oldVChartToFirstVCut_Y :
    oldVChartToFirstVCut K (oldVY K) = firstVCutYPrime K := oldVRawToFirstVCut_X K true

#print axioms firstVCut_X_read
#print axioms firstVCut_Y_read
#print axioms firstVCut_read_normalized_monic
#print axioms oldVChartToFirstVCut_C
#print axioms oldVChartToFirstVCut_X
#print axioms oldVChartToFirstVCut_Y

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
