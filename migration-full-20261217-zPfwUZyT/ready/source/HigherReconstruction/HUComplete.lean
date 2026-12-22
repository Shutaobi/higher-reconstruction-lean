import HigherReconstruction.HUOrder
import HigherReconstruction.D5GeoAdicClosed

/-!
# Completeness for transverse jets; closedness of the actual principal ideal
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



open Height AdicCompletion

theorem separated {f : Ring3 K} (h : ∀ n : ℕ, f ∈ vars K ^ n) : f = 0 := by
  apply MvPowerSeries.ext
  intro d
  rw [map_zero]
  exact jet_iff.mp (h (d.degree+1)) d (Nat.lt_succ_self _)

theorem complete : IsAdicComplete (vars K) (Ring3 K) where
  haus' _ hf := separated fun n => by simpa using Jets.smod.mp (hf n)
  prec' g hg := by
    let f : Ring3 K := fun d => MvPowerSeries.coeff d (g (d.degree+1))
    refine ⟨f,fun n => Jets.smod.mpr (jet_iff.mpr ?_)⟩
    intro d hd
    have he := jet_iff.mp (Jets.smod.mp (hg (show d.degree+1 ≤ n from hd))) d
      (Nat.lt_succ_self _)
    rw [map_sub,sub_eq_zero] at he
    rw [map_sub,sub_eq_zero]
    exact he.symm

theorem order_shift {g f : Ring3 K} {d n : ℕ} (hg : g.order = d)
    (h : g*f ∈ vars K ^ (d+n)) : f ∈ vars K ^ n := by
  have he := order_ordinary h
  rw [MvPowerSeries.order_mul,hg,ENat.coe_add] at he
  exact ordinary_order ((WithTop.add_le_add_iff_left (ENat.coe_ne_top d)).mp he)

/-- If f lies in every finite-jet image of (g), it has a single exact multiplier.
The order shift handles the possible non-unit leading coefficient of g in the ring. -/
theorem principal_closed {g f : Ring3 K}
    (h : ∀ n : ℕ, f ∈ addOne (vars K ^ n) g) : f ∈ Ideal.span {g} := by
  by_cases hg : g = 0
  · subst g
    have hf : f = 0 := by
      apply separated;intro n
      obtain ⟨r,hr⟩ := (add_one_mem _ _ _).mp (h n)
      simpa using hr
    rw [hf]
    exact Ideal.zero_mem _
  let d := g.order.toNat
  have hd : g.order = d := (ENat.coe_toNat (mt MvPowerSeries.order_eq_top_iff.mp hg)).symm
  choose r hr using fun n => (add_one_mem _ _ _).mp (h (d+n))
  have hc : IsAdicCauchy (vars K) (Ring3 K) r := by
    intro m n hmn
    rw [Jets.smod]
    apply order_shift hd
    rw [mul_sub]
    simpa using Ideal.sub_mem _
      (Ideal.pow_le_pow_right (Nat.add_le_add_left hmn d) (hr n)) (hr m)
  letI : IsAdicComplete (vars K) (Ring3 K) := complete
  obtain ⟨s,hs⟩ := IsPrecomplete.prec' (I:=vars K) r hc
  apply Ideal.mem_span_singleton.mpr
  refine ⟨s,sub_eq_zero.mp (separated ?_)⟩
  intro n
  have he := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_left n d) (hr n))
    (Ideal.mul_mem_left _ g (Jets.smod.mp (hs n)))
  rwa [mul_sub,sub_add_sub_cancel] at he

theorem quotient_complete (g : Ring3 K) :
    IsAdicComplete ((vars K).map (Ideal.Quotient.mk (Ideal.span {g})))
      (Ring3 K ⧸ Ideal.span {g}) := by
  letI : IsAdicComplete (vars K) (Ring3 K) := complete
  refine { toIsHausdorff := ?_, toIsPrecomplete := Jets.precomplete_quotient _ Ideal.Quotient.mk_surjective }
  constructor
  intro x hx
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply principal_closed
  intro n
  exact (Jets.quotient_mem _ _ n).mp (by simpa using Jets.smod.mp (hx n))

#print axioms complete
#print axioms principal_closed
#print axioms quotient_complete

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

