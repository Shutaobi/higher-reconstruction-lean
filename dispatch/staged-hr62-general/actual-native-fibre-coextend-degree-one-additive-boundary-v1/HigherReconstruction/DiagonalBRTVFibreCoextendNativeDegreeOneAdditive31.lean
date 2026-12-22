import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneRead31

/-! Addition and subtraction of original degree-one representatives
use the same augmentation, equation multiplication, evaluation and π. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_add31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0)
    {z w : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r t : R}
    (hz : actualFibreCoextendDegreeOneRead31 s J ι z r)
    (hw : actualFibreCoextendDegreeOneRead31 s J ι w t) :
    actualFibreCoextendDegreeOneRead31 s J ι (z+w) (r+t) := by
  obtain ⟨x, c, hx, hFx, hc⟩ := hz
  obtain ⟨y, b, hy, hFy, hb⟩ := hw
  let e := actualFibreCoextendEvalOne31 s (ModuleCat.of S (J.X (0+1)))
  refine ⟨x+y, c+b, ?_, ?_, ?_⟩
  · change J.d 0 (x+y) = e (z+w)
    calc
      _ = J.d 0 x + J.d 0 y := (J.d 0).map_add x y
      _ = e z + e w := congrArg₂ (fun a a' : J.X (0+1) => a+a') hx hy
      _ = _ := (e.map_add z w).symm
  · calc
      F • (x+y) = F • x + F • y := smul_add F x y
      _ = ι c + ι b := congrArg₂ (fun a a' : J.X 0 => a+a') hFx hFy
      _ = _ := (ι.map_add c b).symm
  · exact (map_add s.π c b).trans (congrArg₂ (fun a a' : R => a+a') hc hb)

theorem actualFibreCoextendDegreeOneRead_sub31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0)
    {z w : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r t : R}
    (hz : actualFibreCoextendDegreeOneRead31 s J ι z r)
    (hw : actualFibreCoextendDegreeOneRead31 s J ι w t) :
    actualFibreCoextendDegreeOneRead31 s J ι (z-w) (r-t) := by
  obtain ⟨x, c, hx, hFx, hc⟩ := hz
  obtain ⟨y, b, hy, hFy, hb⟩ := hw
  let e := actualFibreCoextendEvalOne31 s (ModuleCat.of S (J.X (0+1)))
  refine ⟨x-y, c-b, ?_, ?_, ?_⟩
  · change J.d 0 (x-y) = e (z-w)
    calc
      _ = J.d 0 x - J.d 0 y := (J.d 0).map_sub x y
      _ = e z - e w := congrArg₂ (fun a a' : J.X (0+1) => a-a') hx hy
      _ = _ := (e.map_sub z w).symm
  · calc
      F • (x-y) = F • x - F • y := smul_sub F x y
      _ = ι c - ι b := congrArg₂ (fun a a' : J.X 0 => a-a') hFx hFy
      _ = _ := (ι.map_sub c b).symm
  · exact (map_sub s.π c b).trans (congrArg₂ (fun a a' : R => a-a') hc hb)

#print axioms actualFibreCoextendDegreeOneRead_add31
#print axioms actualFibreCoextendDegreeOneRead_sub31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
