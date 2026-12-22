import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecSurjective
import HigherReconstruction.HR67SameFReducedClosedFibreFaceRead

/-! The kernel of the literal same-chart reduction is exactly the
nilradical of the ordinary chart. This checks the algebraic input
for recognizing the glued comparison as a scheme reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry Opposite
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (U : X.Opens)

local instance nativeSameFReductionKernelEqChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFClosedFibreChartReductionRead_ker_eq_nilradical :
    RingHom.ker (nativeSameFClosedFibreChartReductionRead f U) =
      nilradical (NativeSameFClosedFibreChartRing f U) := by
  refine le_antisymm (nativeSameFClosedFibreChartReductionRead_ker_le_nilradical f U) ?_
  intro x hx
  let r := nativeSameFClosedFibreChartReductionRead f U
  letI : _root_.IsReduced (NativeSameFReducedClosedFibreChartRing f U) :=
    nativeSameFReducedClosedFibreChart_isReduced f U
  rw [nilradical, Ideal.zero_eq_bot] at hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  have hn0 : x ^ n = 0 := (Submodule.mem_bot (NativeSameFClosedFibreChartRing f U)).mp hn
  have hr : IsNilpotent (r x) := ⟨n, by rw [← map_pow, hn0, map_zero]⟩
  exact RingHom.mem_ker.mpr hr.eq_zero

#print axioms nativeSameFClosedFibreChartReductionRead_ker_eq_nilradical
end HigherReconstruction.D5ActualAffine
end
