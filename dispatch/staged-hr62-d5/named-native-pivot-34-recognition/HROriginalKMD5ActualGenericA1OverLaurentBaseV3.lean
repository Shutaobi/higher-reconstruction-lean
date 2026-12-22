import HROriginalKMFormalUnitSquareRootFromConstant
import HROriginalKMD5ActualResidualCubicGenericFactor
import HROriginalKMD5ActualGenericCompletedTargetFormalGerm

/-! A separate strengthening of the geometric result. If -360 has a
square root already in the ground field, the literal generic target
completion is A₁ already over K((t)). This does not replace the
geometric base-change statement over arbitrary algebraic closures. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
open GenericDoubleRoot Singular
universe u v
variable {K : Type u} [Field K] [CharZero K] (c : K)

private theorem transverseA1_of_given_unit_roots {L : Type v} [Field L] (σ : Generic K →+* L)
    (s r : (Chart.Disk L)ˣ) (hs : (s : Chart.Disk L)^2 = Y σ c)
    (hr : (r : Chart.Disk L)^2 = R σ c) :
    Nonempty (completeAt (germ σ c) ≃ₐ[L] completeAt (A₁ : Chart.Ring3 L)) := by
  obtain ⟨a, b, w, hp, hq, hw⟩ := choose_scalars σ c s r hs hr
  have hy : IsUnit (Y σ c) := hs ▸ s.isUnit.pow 2
  let φ := Chart.triangular a b w
  have he : φ (germ σ c) = Chart.embed (a : Chart.Disk L)^2 * A₁ := scaled σ c a b w r hy hp hq hw hr
  have hu : IsUnit (Chart.embed (a : Chart.Disk L)^2) := (a.isUnit.map Chart.embed).pow 2
  refine ⟨Ideal.quotientEquivAlg _ _ φ ?_⟩
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span ({A₁} : Set (Chart.Ring3 L)) = Ideal.span ({φ (germ σ c)} : Set (Chart.Ring3 L))
  rw [he, Ideal.span_singleton_mul_left_unit hu]

omit [CharZero K] in
private theorem originalD5GenericCenterSquare : ∃ z : Generic K, z^2 = A c := by
  let x : Base K := b1 (PowerSeries.C : K →+* Base K) (PowerSeries.X : Base K) c
  let j : Base K →+* Generic K := algebraMap (Base K) (Generic K)
  refine ⟨j x, ?_⟩
  change (j x)^2 = j (x^2)
  exact (map_pow j x 2).symm

private theorem originalD5GenericCharZero : CharZero (Generic K) := by
  constructor
  intro n m hnm
  let j : Base K →+* Generic K := algebraMap (Base K) (Generic K)
  have hj : j (PowerSeries.C (n : K)) = j (PowerSeries.C (m : K)) := by
    simpa only [map_natCast] using hnm
  have hC := (IsFractionRing.injective (Base K) (Generic K)) hj
  have hK : (n : K) = (m : K) := by
    simpa only [PowerSeries.constantCoeff_C] using congrArg (PowerSeries.constantCoeff (R := K)) hC
  exact Nat.cast_injective hK

theorem originalD5ExplicitGenericGerm_A1_over_base
    (b : K) (hb : b^2 = (-360 : K)) :
    Nonempty (completeAt (germ (RingHom.id (Generic K)) c) ≃ₐ[Generic K]
      completeAt (A₁ : Chart.Ring3 (Generic K))) := by
  letI : CharZero (Generic K) := originalD5GenericCharZero (K := K)
  let e : Generic K →+* Generic K := RingHom.id _
  let j : Base K →+* Generic K := algebraMap (Base K) (Generic K)
  have hY : PowerSeries.constantCoeff (Y e c) = A c := by
    simp only [Y, e, RingHom.id_apply, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero]
  obtain ⟨a₀, hA₀⟩ := originalD5GenericCenterSquare c
  have hYn : PowerSeries.constantCoeff (Y e c) ≠ 0 :=
    hY.symm ▸ A_ne c
  obtain ⟨s, hs⟩ := formalUnit_sqrt_of_square_constant (Y e c) hYn
    a₀ (hA₀.trans hY.symm)
  have hU : PowerSeries.constantCoeff (originalD5ResidualCubicUnit c) = (-360 : K) :=
    originalD5ResidualCubicUnit_constant c
  have hUn : PowerSeries.constantCoeff (originalD5ResidualCubicUnit c) ≠ 0 := by
    rw [hU]
    norm_num
  obtain ⟨u, hu⟩ := formalUnit_sqrt_of_square_constant (originalD5ResidualCubicUnit c)
    hUn b (hb.trans hU.symm)
  let r₀ : Generic K := j ((PowerSeries.X : Base K)^6 * (u : Base K))
  have hr₀ : r₀^2 = (A c - B c) * (A c - D c) * (A c - E c) := by
    change (j ((PowerSeries.X : Base K)^6 * (u : Base K)))^2 = _
    rw [← map_pow, mul_pow, hu, ← pow_mul]
    exact (originalD5ResidualCubicGeneric_factor c).symm
  have hR : PowerSeries.constantCoeff (R e c) = (A c - B c) * (A c - D c) * (A c - E c) := by
    simp only [R, map_mul, map_sub, hY, PowerSeries.constantCoeff_C, e, RingHom.id_apply]
  have hRn : PowerSeries.constantCoeff (R e c) ≠ 0 := by
    rw [hR]
    obtain ⟨ab, ad, ae, _⟩ := roots_distinct c
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr ad)) (sub_ne_zero.mpr ae)
  obtain ⟨r, hr⟩ := formalUnit_sqrt_of_square_constant (R e c) hRn r₀ (hr₀.trans hR.symm)
  exact transverseA1_of_given_unit_roots c e s r hs hr

theorem originalD5ActualGenericCompletedTarget_A1_over_base
    (disk : D5FormalAmbientRegular_032C_0AFS.{u})
    (completedRegular : RegularLocalThreeCompletion_07NY_0C0S.{u})
    (quotientComplete : NoetherianLocalCompletionQuotient_00MA.{u})
    (b : K) (hb : b^2 = (-360 : K)) :
    letI := originalD5TargetGenericCompletedAlgebra c
    Nonempty (OriginalD5TargetGenericCompleted c ≃ₐ[Generic K]
      completeAt (A₁ : Chart.Ring3 (Generic K))) := by
  letI := originalD5TargetGenericCompletedAlgebra c
  obtain ⟨e⟩ := actualD5GenericCompletedTargetFormalGerm c disk completedRegular quotientComplete
  obtain ⟨f⟩ := originalD5ExplicitGenericGerm_A1_over_base c b hb
  exact ⟨e.trans f⟩

#print axioms originalD5ExplicitGenericGerm_A1_over_base
#print axioms originalD5ActualGenericCompletedTarget_A1_over_base
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMGenericGeometry
