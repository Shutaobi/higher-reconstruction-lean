import D5GeoKMW4ActualDenseFactorization

/-!
The original old v-chart injects into its actual dense D(Pᵥ) localization.
This is proved in the original quotient, without presuming the graph
chart or X_c integral. For P⋅g=(x′y′+2P)h in the polynomial ring, either
coefficient shift gives that each coefficient of h is divisible by P:
take the coefficient of x′y′ times that monomial and subtract the 2P
term. Reassemble h=P⋅h₀ and cancel the nonzero scalar in the ambient
polynomial domain. Consequently the restriction on this genuine old
chart is schematically dense. This does not commute any closure with
completion.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
open scoped BigOperators
universe u
variable (K : Type u) [Field K]

private def densityPoint : Option (Fin 5) → K
  | none => 1
  | some _ => 0

private def densityEval : Cartan K →+* K := MvPolynomial.eval (densityPoint K)

private theorem densityEval_ell (j : Fin 5) : densityEval K (ell K j) = 1 := by
  simp only [densityEval, ell, map_add, MvPolynomial.eval_X, densityPoint, add_zero]

theorem oldUniversal_vProduct_neq_zero : vProduct K ≠ 0 := by
  intro hz
  have h : densityEval K (vProduct K) = 1 := by
    simp only [headProduct, vProduct, map_mul, densityEval_ell, mul_one]
  rw [hz, map_zero] at h
  exact zero_ne_one h

private def densityEquation : OldVPoly K :=
  MvPolynomial.X false * MvPolynomial.X true + MvPolynomial.C (2 * vProduct K)

private theorem densityCoeffDivisible {g h : OldVPoly K}
    (he : MvPolynomial.C (vProduct K) * g = densityEquation K * h) (s : Bool →₀ ℕ) :
    vProduct K ∣ MvPolynomial.coeff s h := by
  let t := Finsupp.single false 1 + (Finsupp.single true 1 + s)
  have hc := congrArg (MvPolynomial.coeff t) he
  have hc' : vProduct K * MvPolynomial.coeff t g =
      MvPolynomial.coeff s h + (2 * vProduct K) * MvPolynomial.coeff t h := by
    simpa only [densityEquation, t, add_mul, mul_assoc, MvPolynomial.coeff_add,
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_mul] using hc
  refine ⟨MvPolynomial.coeff t g - 2 * MvPolynomial.coeff t h, ?_⟩
  calc
    _ = vProduct K * MvPolynomial.coeff t g -
        (2 * vProduct K) * MvPolynomial.coeff t h := by rw [hc', add_sub_cancel_right]
    _ = _ := by ring

private theorem densityPolyDivisible {g h : OldVPoly K}
    (he : MvPolynomial.C (vProduct K) * g = densityEquation K * h) :
    ∃ h₀ : OldVPoly K, h = MvPolynomial.C (vProduct K) * h₀ := by
  classical
  choose b hb using densityCoeffDivisible K he
  let h₀ : OldVPoly K := ∑ s ∈ h.support, MvPolynomial.monomial s (b s)
  use h₀
  calc
    h = ∑ s ∈ h.support, MvPolynomial.monomial s (MvPolynomial.coeff s h) := h.as_sum
    _ = ∑ s ∈ h.support, MvPolynomial.C (vProduct K) * MvPolynomial.monomial s (b s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hb s, MvPolynomial.C_mul_monomial]
    _ = MvPolynomial.C (vProduct K) * h₀ := by unfold h₀; rw [Finset.mul_sum]

theorem oldUniversal_vProduct_cancel_zero (x : OldVChart K)
    (hx : oldVProduct K * x = 0) : x = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
  change oldVMk K (MvPolynomial.C (vProduct K)) * oldVMk K g = 0 at hx
  rw [← (oldVMk K).map_mul] at hx
  have hm : MvPolynomial.C (vProduct K) * g ∈ oldVChartIdeal K :=
    Ideal.Quotient.eq_zero_iff_mem.mp hx
  change MvPolynomial.C (vProduct K) * g ∈
    Ideal.span ({densityEquation K} : Set (OldVPoly K)) at hm
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hm
  obtain ⟨h₀, h₀eq⟩ := densityPolyDivisible K hh
  have hp : (MvPolynomial.C (vProduct K) : OldVPoly K) ≠ 0 := by
    simpa only [ne_eq, MvPolynomial.C_eq_zero] using oldUniversal_vProduct_neq_zero K
  have hEq : g = densityEquation K * h₀ := by
    apply mul_left_cancel₀ hp
    rw [hh, h₀eq]
    ac_rfl
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change g ∈ Ideal.span ({densityEquation K} : Set (OldVPoly K))
  exact Ideal.mem_span_singleton.mpr ⟨h₀, hEq⟩

theorem oldUniversal_vProduct_mul_injective :
    Function.Injective (fun x : OldVChart K => oldVProduct K * x) := by
  intro a b h
  apply sub_eq_zero.mp
  apply oldUniversal_vProduct_cancel_zero K
  change oldVProduct K * a = oldVProduct K * b at h
  rw [mul_sub]
  exact sub_eq_zero.mpr h

private theorem oldUniversal_vProduct_pow_cancel (n : ℕ) {a b : OldVChart K}
    (h : oldVProduct K ^ n * a = oldVProduct K ^ n * b) : a = b := by
  induction n with
  | zero => simpa only [pow_zero, one_mul] using h
  | succ n ih =>
    apply ih
    apply oldUniversal_vProduct_mul_injective K
    simpa only [pow_succ', mul_assoc] using h

local instance oldDensityRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance oldDensityModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance oldDensityAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (oldDensityModule K).toDistribMulAction

theorem oldUniversal_vProduct_localization_injective : Function.Injective (oldVOpen K) := by
  intro a b h
  change algebraMap (OldVChart K) (OldVDense K) a = algebraMap (OldVChart K) (OldVDense K) b at h
  obtain ⟨n, hn⟩ := IsLocalization.Away.exists_of_eq (S := OldVDense K) (oldVProduct K) h
  exact oldUniversal_vProduct_pow_cancel K n hn

#print axioms oldUniversal_vProduct_neq_zero
#print axioms oldUniversal_vProduct_cancel_zero
#print axioms oldUniversal_vProduct_localization_injective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
