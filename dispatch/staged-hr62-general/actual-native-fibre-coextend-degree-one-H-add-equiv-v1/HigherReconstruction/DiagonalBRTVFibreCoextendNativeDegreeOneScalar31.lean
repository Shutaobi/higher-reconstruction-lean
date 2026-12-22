import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneRead31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochain31

/-! The native R-scalar on the degree-one coextension and the same π
give the scalar read, using an ambient preimage of just that scalar. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_smul31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (t : R)
    {z : (actualFibreQuotientHomCochain31 s J).X (0+1)} {r : R}
    (h : actualFibreCoextendDegreeOneRead31 s J ι z r) :
    actualFibreCoextendDegreeOneRead31 s J ι (t • z) (t • r) := by
  obtain ⟨a, rfl⟩ := s.onto t
  obtain ⟨x, c, hx, hFx, hc⟩ := h
  let T := actualAmbientModuleCatAt31 J (0+1)
  let e := actualFibreCoextendEvalOne31 s T
  let zS : actualFibreCoextendRestricted31 s T := z
  have hs : (show actualFibreCoextendRestricted31 s T from s.π a • z) = a • zS := rfl
  refine ⟨a • x, a*c, ?_, ?_, ?_⟩
  · change J.d 0 (a • x) = e (show actualFibreCoextendRestricted31 s T from s.π a • z)
    calc
      _ = a • J.d 0 x := (J.d 0).map_smul a x
      _ = a • e zS := congrArg (fun y : J.X (0+1) => a • y) hx
      _ = e (a • zS) := (e.map_smul a zS).symm
      _ = _ := congrArg e hs.symm
  · calc
      F • (a • x) = (F*a) • x := (mul_smul F a x).symm
      _ = (a*F) • x := congrArg (fun p : S => p • x) (mul_comm F a)
      _ = a • (F • x) := mul_smul a F x
      _ = a • ι c := congrArg (fun y : J.X 0 => a • y) hFx
      _ = ι (a*c) := (ι.map_smul a c).symm
  · change s.π (a*c) = s.π a * r
    exact (map_mul s.π a c).trans (congrArg (fun b : R => s.π a * b) hc)

#print axioms actualFibreCoextendDegreeOneRead_smul31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
