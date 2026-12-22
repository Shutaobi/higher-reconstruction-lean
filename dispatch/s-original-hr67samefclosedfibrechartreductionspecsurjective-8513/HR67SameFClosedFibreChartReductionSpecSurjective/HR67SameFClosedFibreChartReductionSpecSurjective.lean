import HigherReconstruction.HR67SameFClosedFibreAffineChartReduction
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! On the original affine closed-fibre window, the literal reduction
has nilpotent kernel and is surjective on prime points. Passing through
this same reduction before an ordinary window map leaves its image
unchanged. No coverage of a union or global reduction is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (W : X.Opens)

local instance nativeSameFReductionSpecChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreChartReductionRead_ker_le_nilradical :
    RingHom.ker (nativeSameFClosedFibreChartReductionRead f W) ≤
      nilradical (NativeSameFClosedFibreChartRing f W) := by
  intro z hz
  let J := nativeSameFClosedFibreChartIdeal f W
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : x ∈ J.radical := Ideal.Quotient.eq_zero_iff_mem.mp
    ((nativeSameFClosedFibreChartReductionRead_mk f W x).symm.trans (RingHom.mem_ker.mp hz))
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  have hpow : (Ideal.Quotient.mk J x) ^ n = 0 :=
    (map_pow (Ideal.Quotient.mk J) x n).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hn)
  rw [nilradical, Ideal.zero_eq_bot]
  exact Ideal.mem_radical_iff.mpr
    ⟨n, (Submodule.mem_bot (NativeSameFClosedFibreChartRing f W)).mpr hpow⟩

theorem nativeSameFClosedFibreChartReductionSpec_base_surjective :
    Function.Surjective
      (Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))).base := by
  let J := nativeSameFClosedFibreChartIdeal f W
  let r := nativeSameFClosedFibreChartReductionRead f W
  have sr : Function.Surjective r :=
    Ideal.Quotient.factor_surjective (Ideal.le_radical : J ≤ J.radical)
  have all : PrimeSpectrum.zeroLocus (RingHom.ker r : Set (NativeSameFClosedFibreChartRing f W)) =
      Set.univ :=
    (PrimeSpectrum.zeroLocus_eq_univ_iff _).mpr
      (SetLike.coe_subset_coe.mpr (nativeSameFClosedFibreChartReductionRead_ker_le_nilradical f W))
  change Function.Surjective (PrimeSpectrum.comap r)
  exact Set.range_eq_univ.mp
    ((PrimeSpectrum.range_comap_of_surjective (NativeSameFReducedClosedFibreChartRing f W) r sr).trans all)

theorem nativeSameFClosedFibreChartReductionSpec_comp_range {Y : Scheme.{u}}
    (g : Spec (CommRingCat.of (NativeSameFClosedFibreChartRing f W)) ⟶ Y) :
    Set.range ((Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))) ≫ g).base =
      Set.range g.base := by
  let i := Spec.map (CommRingCat.ofHom (nativeSameFClosedFibreChartReductionRead f W))
  change Set.range (i ≫ g).base = Set.range g.base
  ext z
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨i.base p, by simpa only [Scheme.comp_base_apply] using hp⟩
  · rintro ⟨q, hq⟩
    obtain ⟨p, hp⟩ := nativeSameFClosedFibreChartReductionSpec_base_surjective f W q
    have step : i.base p = q := hp
    exact ⟨p, by rw [Scheme.comp_base_apply, step, hq]⟩

#print axioms nativeSameFClosedFibreChartReductionRead_ker_le_nilradical
#print axioms nativeSameFClosedFibreChartReductionSpec_base_surjective
#print axioms nativeSameFClosedFibreChartReductionSpec_comp_range
end HigherReconstruction.D5ActualAffine
end
