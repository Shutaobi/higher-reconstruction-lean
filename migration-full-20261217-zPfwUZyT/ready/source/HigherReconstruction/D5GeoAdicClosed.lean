import HigherReconstruction.D5GeoAdicCriteria
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Closedness of the principal hypersurface ideal

No Noetherian assertion on the formal ring is needed: multiplication by
a nonzero series of order d shifts every order by exactly d.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Affine
open GenericDoubleRoot Weyl Singular
variable {K : Type*} [Field K]

open OrdinaryFamilyJet Height AdicCompletion

theorem cancel_order {g f : S K} {d n : ℕ} (hg : g.order = d)
    (h : g*f ∈ ordinary K ^ (d+n)) : f ∈ ordinary K ^ n := by
  have he := order_ordinary h
  rw [MvPowerSeries.order_mul,hg,ENat.coe_add] at he
  exact ordinary_order ((WithTop.add_le_add_iff_left (ENat.coe_ne_top d)).mp he)

theorem principal_closed {g f : S K} (hg : g ≠ 0)
    (h : ∀ n : ℕ, f ∈ addOne (ordinary K ^ n) g) : f ∈ Ideal.span {g} := by
  let d := g.order.toNat
  have hd : g.order = d := (ENat.coe_toNat (mt MvPowerSeries.order_eq_top_iff.mp hg)).symm
  choose r hr using fun n => (add_one_mem _ _ _).mp (h (d+n))
  have hc : IsAdicCauchy (ordinary K) (S K) r := by
    intro m n hmn
    rw [Jets.smod]
    apply cancel_order hd
    rw [mul_sub]
    simpa using Ideal.sub_mem _
      (Ideal.pow_le_pow_right (Nat.add_le_add_left hmn d) (hr n)) (hr m)
  letI : IsAdicComplete (ordinary K) (S K) := complete
  obtain ⟨s,hs⟩ := IsPrecomplete.prec' (I:=ordinary K) r hc
  apply Ideal.mem_span_singleton.mpr
  refine ⟨s,sub_eq_zero.mp (separated ?_)⟩
  intro n
  have he := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_left n d) (hr n))
    (Ideal.mul_mem_left _ g (Jets.smod.mp (hs n)))
  rwa [mul_sub,sub_add_sub_cancel] at he

theorem quotient_complete {g : S K} (hg : g ≠ 0) :
    IsAdicComplete ((ordinary K).map (Ideal.Quotient.mk (Ideal.span {g})))
      (S K ⧸ Ideal.span {g}) := by
  letI : IsAdicComplete (ordinary K) (S K) := complete
  refine { toIsHausdorff := ?_, toIsPrecomplete := Jets.precomplete_quotient _ Ideal.Quotient.mk_surjective }
  constructor
  intro x hx
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply principal_closed hg
  intro n
  exact (Jets.quotient_mem _ _ n).mp (by simpa using Jets.smod.mp (hx n))

theorem complete_germ [CharZero K] (c : K) :
    IsAdicComplete (maximal c) (Local.BaseRing c) := quotient_complete (Local.H_nonzero c)

end Affine

end HigherReconstruction.D5Contact.Formal.Geometry
