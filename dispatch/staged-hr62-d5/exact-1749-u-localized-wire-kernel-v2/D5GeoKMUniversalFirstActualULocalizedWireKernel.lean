import D5GeoKMUniversalFirstActualUAOpenSaturation
import Mathlib.RingTheory.Localization.Ideal

/-! The original first u-chart incidence ideal, after inverting P_u, is
exactly the kernel of evaluation on the genuine sixth closed cut. The
kernel remains unchanged when restricting to the actual D(A), where
the incidence equations are the original first graph equations. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u
variable (K : Type u) [Field K]

/-- This proof is elaborated with abstract carriers, before applying
it to the literal coefficient and chart maps of the first K–M graph. -/
private theorem away_read_ker_map
    {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra T U] (f : R →+* T) (x : R) (y : T) (hxy : f x = y)
    [IsLocalization.Away x S] [IsLocalization.Away y U]
    (g : S →+* U) (hg : ∀ a, g (algebraMap R S a) = algebraMap T U (f a)) :
    RingHom.ker g = (RingHom.ker f).map (algebraMap R S) := by
  let I := (RingHom.ker f).map (algebraMap R S)
  apply le_antisymm
  · intro b hb
    have h0 : g b = 0 := RingHom.mem_ker.mp hb
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := S) x b
    have ha0 : algebraMap T U (f a) = 0 := by
      have hy := congrArg g ha
      rw [map_mul, map_pow, h0, zero_mul, hg] at hy
      exact hy.symm
    obtain ⟨m, hm⟩ := IsLocalization.Away.exists_of_eq (S := U) y
      (ha0.trans ((algebraMap T U).map_zero).symm)
    have hm0 : f (x ^ m * a) = 0 := by rw [map_mul, map_pow, hxy, hm, mul_zero]
    have hI : algebraMap R S (x ^ m * a) ∈ I :=
      Ideal.mem_map_of_mem (algebraMap R S) (RingHom.mem_ker.mpr hm0)
    rw [map_mul, map_pow] at hI
    have hx : IsUnit (algebraMap R S x) := IsLocalization.Away.algebraMap_isUnit (S := S) x
    have hA : algebraMap R S a ∈ I := (Ideal.unit_mul_mem_iff_mem I (hx.pow m)).mp hI
    rw [← ha, mul_comm] at hA
    exact (Ideal.unit_mul_mem_iff_mem I (hx.pow n)).mp hA
  · apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    have hb0 : f b = 0 := RingHom.mem_ker.mp hb
    change g (algebraMap R S b) = 0
    rw [hg, hb0, map_zero]

private theorem away_read_surjective
    {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [Algebra R S] [Algebra T U] (f : R →+* T) (x : R) (y : T) (hxy : f x = y)
    [IsLocalization.Away x S] [IsLocalization.Away y U]
    (g : S →+* U) (hg : ∀ a, g (algebraMap R S a) = algebraMap T U (f a))
    (hf : Function.Surjective f) : Function.Surjective g := by
  intro b
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (S := U) y b
  obtain ⟨z, hz⟩ := hf a
  let v := IsLocalization.Away.invSelf (S := S) x
  let p := algebraMap T U y
  have hp : IsUnit p := IsLocalization.Away.algebraMap_isUnit (S := U) y
  have hInv : p * g v = 1 := by
    have h := congrArg g (IsLocalization.Away.mul_invSelf (S := S) x)
    rw [map_mul, map_one, hg, hxy] at h
    exact h
  refine ⟨algebraMap R S z * v ^ n, ?_⟩
  apply (hp.pow n).mul_right_cancel
  rw [map_mul, map_pow, hg]
  calc
    _ = algebraMap T U (f z) * (p * g v) ^ n := by
      rw [mul_pow]
      ac_rfl
    _ = _ := by
      rw [hInv, one_pow, mul_one, hz]
      exact ha.symm

theorem firstURawToChart_ker :
    RingHom.ker (firstURawToChart K) = firstUProdWireIdeal K := by
  ext a
  simp only [RingHom.mem_ker]
  constructor
  · intro h
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply (actualFirstUCutEquiv K).injective
    rw [map_zero]
    change firstUProductCutToChart K (firstUProductCutRead K a) = 0
    rwa [firstUProductCutToChart_read]
  · intro h
    have hh : firstUProductCutRead K a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    rw [← firstUProductCutToChart_read, hh, map_zero]

theorem firstURawToChart_surjective : Function.Surjective (firstURawToChart K) := by
  intro x
  obtain ⟨z, hz⟩ := (actualFirstUCutEquiv K).surjective x
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective z
  refine ⟨a, ?_⟩
  change firstUProductCutRead K a = z at ha
  rw [← firstUProductCutToChart_read, ha]
  exact hz

private theorem firstUProductPuToSixth_read (a : FirstUProduct K) :
    firstUProductPuToSixth K (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
      oldUPrincipalRead K (firstURawToChart K a) := by
  unfold firstUProductPuToSixth
  apply IsLocalization.Away.lift_eq

private theorem firstURawToChart_exactPu :
    firstURawToChart K (MvPolynomial.C (oldUPu K)) = oldUCoeff K (oldUPu K) :=
  firstURawToChart_C K (oldUPu K)

private theorem firstUSixth_localized_read_ker :
    RingHom.ker (firstUProductPuToSixth K) =
      (RingHom.ker (firstURawToChart K)).map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) :=
  away_read_ker_map (R := FirstUProduct K) (S := firstUProductOriginalPu K)
    (T := OldUChart K) (U := OldUPrincipal K) (firstURawToChart K)
    (MvPolynomial.C (oldUPu K)) (oldUCoeff K (oldUPu K)) (firstURawToChart_exactPu K)
    (firstUProductPuToSixth K) (firstUProductPuToSixth_read K)

theorem firstUSixth_localized_wire_kernel :
    RingHom.ker (firstUProductPuToSixth K) =
      (firstUProdWireIdeal K).map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) :=
  (firstUSixth_localized_read_ker K).trans
    (congrArg (fun I : Ideal (FirstUProduct K) =>
      I.map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K))) (firstURawToChart_ker K))

theorem firstUSixth_localized_wire_surjective :
    Function.Surjective (firstUProductPuToSixth K) :=
  away_read_surjective (R := FirstUProduct K) (S := firstUProductOriginalPu K)
    (T := OldUChart K) (U := OldUPrincipal K) (firstURawToChart K)
    (MvPolynomial.C (oldUPu K)) (oldUCoeff K (oldUPu K)) (firstURawToChart_exactPu K)
    (firstUProductPuToSixth K) (firstUProductPuToSixth_read K) (firstURawToChart_surjective K)

variable [CharZero K]

theorem firstUSixth_original_A_open_closure_kernel :
    RingHom.ker ((oldUPrincipalARead K).comp (firstUProductPuToSixth K)) =
      (firstUProdWireIdeal K).map (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) :=
  (firstUSixth_actualA_kernel K).trans (firstUSixth_localized_wire_kernel K)

#print axioms firstURawToChart_ker
#print axioms firstURawToChart_surjective
#print axioms firstUSixth_localized_wire_kernel
#print axioms firstUSixth_localized_wire_surjective
#print axioms firstUSixth_original_A_open_closure_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
