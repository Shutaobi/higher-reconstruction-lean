import HigherReconstruction.D5GeoSurfaceWeight
import HigherReconstruction.D5GeoSourceFiniteSlice

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedInjective
open Chart (Axis Ring3)
open FiniteWeighted (sourceWeights)
open CovariantChart (onCentral)
universe u
variable {K : Type u} [Field K]

local notation "F₀" => (Surface.surf : Ring3 K)
local notation "part" => MvPowerSeries.weightedHomogeneousComponent sourceWeights
local notation "wt" => Finsupp.weight sourceWeights

private theorem part_idem (f : Ring3 K) (n : ℕ) :
    part n (part n f) = part n f :=
  (MvPowerSeries.isWeightedHomogeneous_iff_eq_weightedHomogeneousComponent.mp
    (MvPowerSeries.isWeightedHomogeneous_weightedHomogeneousComponent sourceWeights f n)).symm

variable [CharZero K]

theorem kernel_factor (ι : K) (hi : ι^2 = -1) (f : Ring3 K)
    (hf : onCentral ι hi (SurfaceWeight.quotientMap f) = 0) :
    ∃ h : Ring3 K, f = F₀*h := by
  classical
  have hs (n : ℕ) : ∃ a : Ring3 K, part n f = F₀*a :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
      (SourceFiniteSlice.zero_quotient_slice ι hi f hf n))
  choose b hb using hs
  let h : Ring3 K := fun e => MvPowerSeries.coeff e (b (16+wt e))
  have hh (n : ℕ) : part n h = part n (b (16+n)) := by
    apply MvPowerSeries.ext
    intro e
    simp only [MvPowerSeries.coeff_weightedHomogeneousComponent]
    by_cases he : wt e = n
    · simp only [if_pos he]
      change MvPowerSeries.coeff e (b (16+wt e)) = _
      rw [he]
    · simp only [if_neg he]
  have heq (n : ℕ) : part n f = part n (F₀*h) := by
    by_cases hn : n < 16
    · calc
        part n f = part n (part n f) := (part_idem f n).symm
        _ = part n (F₀*b n) := congrArg (part n) (hb n)
        _ = 0 := SurfaceWeight.surface_mul_below (b n) n hn
        _ = part n (F₀*h) := (SurfaceWeight.surface_mul_below h n hn).symm
    · obtain ⟨m,rfl⟩ : ∃ m : ℕ, n = 16+m := ⟨n-16,by omega⟩
      calc
        part (16+m) f = part (16+m) (part (16+m) f) := (part_idem f (16+m)).symm
        _ = part (16+m) (F₀*b (16+m)) := congrArg (part (16+m)) (hb (16+m))
        _ = F₀*part m (b (16+m)) := SurfaceWeight.surface_mul_slice (b (16+m)) m
        _ = F₀*part m h := congrArg (fun u => F₀*u) (hh m).symm
        _ = part (16+m) (F₀*h) := (SurfaceWeight.surface_mul_slice h m).symm
  refine ⟨h, MvPowerSeries.ext ?_⟩
  intro e
  simpa only [MvPowerSeries.coeff_weightedHomogeneousComponent, if_pos rfl] using
    congrArg (fun v : Ring3 K => MvPowerSeries.coeff e v) (heq (wt e))

theorem onCentral_injective (ι : K) (hi : ι^2 = -1) :
    Function.Injective (onCentral ι hi) := by
  intro x y hxy
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (x-y)
  change SurfaceWeight.quotientMap f = x-y at hf
  have hz : onCentral ι hi (SurfaceWeight.quotientMap f) = 0 := by
    rw [hf,map_sub,hxy,sub_self]
  obtain ⟨a,ha⟩ := kernel_factor ι hi f hz
  have hq : SurfaceWeight.quotientMap f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨a,ha⟩)
  exact sub_eq_zero.mp (hf.symm.trans hq)

#print axioms kernel_factor
#print axioms onCentral_injective
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.FixedInjective
end
