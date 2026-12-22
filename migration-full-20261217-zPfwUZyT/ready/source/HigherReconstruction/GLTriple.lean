import HigherReconstruction.GLLast
import HigherReconstruction.FND5
import HigherReconstruction.FVGerm

/-!
# A regular sequence of length three in the actual completed D₅ ring
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Local
open IsLocalRing Singular V Section Height
open FiniteQuotient.Recognition.Periodic.Depth
open MvPowerSeries (X)
universe u
variable {K : Type u} [Field K] [CharZero K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)



abbrev time : BaseRing c := Ideal.Quotient.mk (equation c) 𝕋

omit [CharZero K] in
theorem one_cut (u : BaseRing c) :
    u ∈ part [dy c] (BaseRing c) ↔ dy c ∣ u := by
  rw [scalar,ideal,ideal,bot_sup_eq,Ideal.mem_span_singleton]

omit [CharZero K] in
theorem pair_cut (f : S K) :
    Ideal.Quotient.mk (equation c) f ∈ part [dz c,dy c] (BaseRing c) ↔
    f ∈ twoEquations c := by
  rw [cons,twoEquations,add_one_mem]
  constructor
  · rintro ⟨w,hw,u,he⟩
    obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
    refine ⟨v,(quotient_add _).mp ?_⟩
    rw [map_sub,map_mul,←he,smul_eq_mul]
    change dy c ∣ w + dz c * _ - dz c * _
    rw [add_sub_cancel_right]
    exact (one_cut c w).mp hw
  · rintro ⟨v,hv⟩
    have e := (quotient_add _).mpr hv
    refine ⟨_,(one_cut c _).mpr e,Ideal.Quotient.mk _ v,?_⟩
    rw [map_sub,map_mul,smul_eq_mul,dz,sub_add_cancel]

theorem depth_three : Weak (BaseRing c) [time c,dz c,dy c] := by
  rw [Weak,Weak,Weak]
  refine ⟨⟨⟨trivial,?_⟩,?_⟩,?_⟩
  · intro v h
    rw [nil,smul_eq_mul] at h
    rw [nil]
    exact (pair c).cancel (h.trans (mul_zero _).symm)
  · intro v h
    rw [one_cut,smul_eq_mul] at h
    exact (one_cut c v).mpr ((pair c).reduce _ h)
  · intro v h
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [smul_eq_mul,time,←map_mul,pair_cut] at h
    exact (pair_cut c f).mpr (regular_time c f h)

omit [CharZero K] in
theorem in_maximal [IsLocalRing (BaseRing c)] :
    ∀ w ∈ [time c,dz c,dy c], w ∈ maximalIdeal (BaseRing c) := by
  have eq : Ideal.comap (Ideal.Quotient.mk (equation c)) (maximalIdeal (BaseRing c)) =
      maximalIdeal (S K) := eq_maximalIdeal
        (Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective)
  intro w hw
  rcases List.mem_cons.mp hw with rfl|h
  · change 𝕋 ∈ Ideal.comap (Ideal.Quotient.mk (equation c)) (maximalIdeal (BaseRing c))
    rw [eq]
    change ¬IsUnit 𝕋
    rw [MvPowerSeries.isUnit_iff_constantCoeff,MvPowerSeries.constantCoeff_X]
    exact not_isUnit_zero
  rcases List.mem_cons.mp h with rfl|h
  · change relZ c ∈ Ideal.comap (Ideal.Quotient.mk (equation c)) (maximalIdeal (BaseRing c))
    rw [eq]
    exact (proper_section c).le (section_z c)
  · rw [List.mem_singleton] at h
    subst w
    change relY c ∈ Ideal.comap (Ideal.Quotient.mk (equation c)) (maximalIdeal (BaseRing c))
    rw [eq]
    exact (proper_section c).le (section_y c)

#print axioms depth_three
#print axioms in_maximal

end HigherReconstruction.D5Contact.Formal.Geometry.Local

