import HigherReconstruction.PeifferPSDigits
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Ideal.Maps

/-! # Uniform lifts of finite generating sets for the coefficient ideal -/
noncomputable section
namespace HigherReconstruction.SeriesRing
open PowerSeries
universe u v w
variable {A : Type u} [CommRing A]

variable [IsNoetherianRing A]

theorem heads (I : Ideal (PowerSeries A)) :
    ∃ (t : Finset A) (F : ↥t → PowerSeries A), (∀ i, F i ∈ I) ∧
      ∀ x : I, ∃ (c : ↥t → A) (z : PowerSeries A),
        x.val = (∑ i, C (c i) * F i) + X*z := by
  classical
  have onto : Function.Surjective (constantCoeff (R:=A)) := fun a => ⟨C a,constantCoeff_C a⟩
  obtain ⟨t,ht⟩ := (isNoetherianRing_iff_ideal_fg A).mp inferInstance
    (I.map constantCoeff)
  have lift (i : ↥t) : ∃ y ∈ I, constantCoeff y = i.val := by
    apply (Ideal.mem_map_iff_of_surjective _ onto).mp
    rw [←ht]
    exact Submodule.subset_span i.property
  choose F hF hf using lift
  refine ⟨t,F,hF,?_⟩
  intro x
  have h : constantCoeff x.val ∈ I.map constantCoeff :=
    Ideal.mem_map_of_mem _ x.property
  let v : ↥t → A := fun a => a.val
  have e : Set.range v = (t : Set A) := Subtype.range_coe
  rw [←ht,←e] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp h
  have div : X ∣ x.val - ∑ i, C (c i)*F i := by
    apply X_dvd_iff.mpr
    rw [map_sub,map_sum,sub_eq_zero]
    simp only [map_mul,constantCoeff_C,hf]
    exact hc.symm
  obtain ⟨z,hz⟩ := div
  exact ⟨c,z,by rw [←hz,add_sub_cancel]⟩

omit [IsNoetherianRing A] in
theorem span_finite {ι : Type u} [Finite ι] (F : ι → PowerSeries A) :
    (Ideal.span (Set.range F)).FG :=
  Submodule.fg_def.mpr ⟨_,Set.finite_range F,rfl⟩

theorem saturated (I : Ideal (PowerSeries A))
    (sat : ∀ y : PowerSeries A, X*y ∈ I → y ∈ I) : I.FG := by
  obtain ⟨t,F,hF,step⟩ := heads I
  choose digit z hz using step
  have hz' (x : I) : z x ∈ I := by
    apply sat
    have h : ∑ i, C (digit x i)*F i ∈ I :=
      I.sum_mem (fun i _ => I.mul_mem_left _ (hF i))
    rw [←add_mem_cancel_left h,←hz]
    exact x.property
  let g : I → I := fun x => ⟨z x,hz' x⟩
  have e : I = Ideal.span (Set.range F) := by
    apply le_antisymm
    · intro y hy
      let x : I := ⟨y,hy⟩
      have he : y = ∑ i, expandDigits digit g x i * F i :=
        expansion (fun v : I => v.val) F digit g hz x
      rw [he]
      exact Submodule.sum_mem _ fun i _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span (Set.mem_range_self i))
    · exact Ideal.span_le.mpr (Set.range_subset_iff.mpr hF)
  exact e.symm ▸ span_finite F

#print axioms heads
#print axioms saturated
end HigherReconstruction.SeriesRing

