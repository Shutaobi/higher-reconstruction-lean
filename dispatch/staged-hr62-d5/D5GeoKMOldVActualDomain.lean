import D5GeoKMOldVProductSchematicallyDense
import D5GeoKMW4ActualDenseEquiv
import D5GeoKMW4UniversalLocalizationInjective

/-!
The actual old v=1 ring is integral in characteristic zero. The proof
uses the proved schematic density of its own Pᵥ-open plus the two-sided
dense overlap with the genuine polynomial pivot. It is not an assumption
of integrality in the earlier graph closure calculation, and it does
not say that the completed base change stays integral.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
universe u
variable (K : Type u) [Field K]

local instance oldDomainOldRing : CommRing (OldVChart K) :=
  Ideal.Quotient.commRing (oldVChartIdeal K)
local instance oldDomainOldModule : Module (OldVChart K) (OldVChart K) :=
  @Semiring.toModule (OldVChart K) (Ideal.Quotient.semiring (oldVChartIdeal K))
local instance oldDomainOldAction : DistribMulAction (OldVChart K) (OldVChart K) :=
  (oldDomainOldModule K).toDistribMulAction
local instance oldDomainPivotRing : CommRing (E4 K) :=
  Ideal.Quotient.commRing (pivotIdeal K)
local instance oldDomainPivotModule : Module (E4 K) (E4 K) :=
  @Semiring.toModule (E4 K) (Ideal.Quotient.semiring (pivotIdeal K))
local instance oldDomainPivotAction : DistribMulAction (E4 K) (E4 K) :=
  (oldDomainPivotModule K).toDistribMulAction

private theorem actual_universal_pivot_domain : IsDomain (E4 K) :=
  (universal_w4_eliminate_U K).toMulEquiv.isDomain (E4Free K)

private theorem actual_universal_pivot_dense_domain : IsDomain (E4Dense K) := by
  letI : IsDomain (E4 K) := actual_universal_pivot_domain K
  have h : Submonoid.powers (eCoeff K (vProduct K)) ≤ nonZeroDivisors (E4 K) := by
    intro a ha
    obtain ⟨n, rfl⟩ := ha
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (universal_w4_vProduct_ne_zero K))
  exact IsLocalization.isDomain_localization h

theorem actual_universal_oldV_domain [CharZero K] : IsDomain (OldVChart K) := by
  letI : IsDomain (E4Dense K) := actual_universal_pivot_dense_domain K
  letI : IsDomain (OldVDense K) :=
    (universal_w4_actual_dense_equiv K).symm.toMulEquiv.isDomain (E4Dense K)
  let f := oldVOpen K
  have hf : Function.Injective f := oldUniversal_vProduct_localization_injective K
  exact
    { hf.isLeftCancelMulZero f f.map_zero f.map_mul,
      hf.isRightCancelMulZero f f.map_zero f.map_mul with
      exists_pair_ne := ⟨0, 1, fun h => by
        have h' := congrArg f h
        rw [f.map_zero, f.map_one] at h'
        exact zero_ne_one h'⟩ }

#print axioms actual_universal_oldV_domain

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.W4Universal
end
