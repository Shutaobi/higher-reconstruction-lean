import HigherReconstruction.PaperJoins.Sec031CFActualGlobalChartFromFinitePhysicalRelations

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
open Star NativeEdgeOrder31
open scoped Classical BigOperators
variable {K : Type} [Field K]
local instance (b m : ℕ) : Fintype (Option (Top b m)) := Fintype.ofFinite _
/-- Coordinate vector corresponding to one actual physical density generator. -/
def originalDensityBasis31 {b m : ℕ} (i : Option (Top b m)) :
    Option (Top b m) → K := fun j => if j = i then 1 else 0

variable [LinearOrder K]

/-- A genuine linear integral on the finite *physical density span* fixes
the mass of every relation.  No identity between graph operators, CF7 or
Stokes is a premise.  This is the finite restriction of the linearity of the
actual configuration-space integral, not arbitrary global chart linearity. -/
theorem actual_finite_density_integral_supplies_all_relations31
    {b m : ℕ} (τ : K) (w : Top b m → K)
    (J : LinearMap.range (rows K b m) →ₗ[K] K)
    (read : ∀ i : Option (Top b m),
      J ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i)) = valAt τ w i)
    (c : Option (Top b m) → K) (hc : rows K b m c = 0) :
    masses τ w c = 0 := by
  classical
  have decomp : c = ∑ i : Option (Top b m), c i • (originalDensityBasis31 (K:=K) i) := by
    funext j
    simp [originalDensityBasis31, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite]
  have atBasis (i : Option (Top b m)) :
      masses τ w (originalDensityBasis31 (K:=K) i) = valAt τ w i := by
    change (∑ j : Option (Top b m), (if j=i then (1:K) else 0) • valAt τ w j) = _
    simp
  have same : masses τ w c = J ((rows K b m).rangeRestrict c) := by
    conv_lhs => rw [decomp]
    conv_rhs => rw [decomp]
    simp only [map_sum, map_smul, atBasis, read]
  rw [same]
  have hr : (rows K b m).rangeRestrict c = 0 := Subtype.ext hc
  rw [hr, map_zero]

variable [CharZero K]

/-- This consumes the *same* geometric integration at every arity.  The
unscaled graph density has integral τ^(2b+m) times its published normalized
weight; the none generator is the genuine one-star kernel.  The global
analytic witness is thus obtained without an extra arbitrary rel hypothesis. -/
theorem actual_linear_density_integrals_supply_one_CF_chart31
    (pos : (0:K) < 1) (τ : K) (hτ : τ ≠ 0)
    (w : (b m : ℕ) → Top b m → K)
    (J : ∀ b m, LinearMap.range (rows K b m) →ₗ[K] K)
    (read : ∀ b m (i : Option (Top b m)),
      J b m ((rows K b m).rangeRestrict (originalDensityBasis31 (K:=K) i)) = valAt τ (w b m) i) :
    ∃ A : Star.Analytic K K, A.τ = τ ∧ A.scalar = RingHom.id K ∧
      (∀ b m, ∃ I : LinearMap.range (rows K b m) →ₗ[K] K,
        ∀ z : LinearMap.range (rows K b m), A.chart b m z.val = I z) ∧
      ∀ b m (s : Top b m), (A.volumes b m).weight (frame s) = w b m s := by
  apply actual_global_chart31 pos τ hτ w
  intro b m c h
  exact actual_finite_density_integral_supplies_all_relations31 τ (w b m)
    (J b m) (read b m) c h

#print axioms actual_finite_density_integral_supplies_all_relations31
#print axioms actual_linear_density_integrals_supply_one_CF_chart31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeMomentSingleDonor31
end
