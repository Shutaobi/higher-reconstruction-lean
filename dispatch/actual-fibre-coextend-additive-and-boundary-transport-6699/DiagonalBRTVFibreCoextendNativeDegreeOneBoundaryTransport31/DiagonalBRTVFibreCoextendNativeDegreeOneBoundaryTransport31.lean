import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneAdditive31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneReadZero31

/-! The same degree-one read transports under actual boundaries in the
same quotient-Hom R-cochain. This is a representative statement. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_of_sub_boundary31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0)
    {z w : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r : R}
    (hz : actualFibreCoextendDegreeOneRead31 s J ι z r)
    (hb : actualFibreCoextendDegreeOneBoundary31 s J (w-z)) :
    actualFibreCoextendDegreeOneRead31 s J ι w r := by
  have hzero := actualFibreCoextendDegreeOneRead_zero_of_boundary31 s J ι hb
  have hadd := actualFibreCoextendDegreeOneRead_add31 s J ι hzero hz
  simpa only [sub_add_cancel, zero_add] using hadd

theorem actualFibreCoextendDegreeOneRead_eq_iff_sub_boundary31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0)
    (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    {z w : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r t : R}
    (hz : actualFibreCoextendDegreeOneRead31 s J ι z r)
    (hw : actualFibreCoextendDegreeOneRead31 s J ι w t) :
    r = t ↔ actualFibreCoextendDegreeOneBoundary31 s J (z-w) := calc
  r = t ↔ r-t = 0 := sub_eq_zero.symm
  _ ↔ _ := actualFibreCoextendDegreeOneRead_eq_zero_iff31 s J ι hι h₀
    (actualFibreCoextendDegreeOneRead_sub31 s J ι hz hw)

#print axioms actualFibreCoextendDegreeOneRead_of_sub_boundary31
#print axioms actualFibreCoextendDegreeOneRead_eq_iff_sub_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
