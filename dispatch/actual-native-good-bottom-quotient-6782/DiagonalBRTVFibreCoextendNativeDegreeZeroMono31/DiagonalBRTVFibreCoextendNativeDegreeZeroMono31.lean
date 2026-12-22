import HigherReconstruction.DiagonalBRTVFibreCoextendNativeKernelComparison31

/-! A zero cycle in the original degree-zero quotient Hom is zero:
its value lies in the very same augmented copy of the ambient ring
and is killed by the original nonzerodivisor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomCochain_zeroCycle_eq_zero31 [Fintype I] (s : Fibre k R F)
    (a : Affine F) (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0)
    (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    (z : (actualFibreQuotientHomCochain31 s J).X 0)
    (hz : (actualFibreQuotientHomCochain31 s J).d 0 z = 0) : z = 0 := by
  let e := actualFibreQuotientHomEvalOneChain31 s J
  have hz' : (actualFibreQuotientHomRestrictedCochain31 s J).d 0 z = 0 := hz
  have hd : J.d 0 (e.app 0 z) = 0 :=
    (e.comm 0 z).trans ((congrArg (e.app (0+1)) hz').trans (map_zero (e.app (0+1))))
  have hker : e.app 0 z ∈ LinearMap.ker (J.d 0) :=
    (show e.app 0 z ∈ LinearMap.ker (J.d 0) ↔
      J.d 0 (e.app 0 z) = 0 from LinearMap.mem_ker).mpr hd
  have hRan : e.app 0 z ∈ LinearMap.range ι := by
    rw [← LinearMap.exact_iff.mp h₀]
    exact hker
  obtain ⟨c, hc⟩ := hRan
  have hF : F • e.app 0 z = 0 := actualFibreQuotientHomEvalOne_kill31 s J 0 z
  have hιF : ι (F*c) = 0 :=
    (ι.map_smul F c).trans ((congrArg (fun x : J.X 0 => F • x) hc).trans hF)
  have hFc : F*c = 0 := hι (hιF.trans (map_zero ι).symm)
  have hc0 : c = 0 := a.nonzerodivisor (hFc.trans (mul_zero F).symm)
  have hev : e.app 0 z = e.app 0 0 :=
    hc.symm.trans ((congrArg ι hc0).trans ((map_zero ι).trans (map_zero (e.app 0)).symm))
  exact actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J 0) hev

theorem actualFibreQuotientHomCochain_zeroD_injective31 [Fintype I] (s : Fibre k R F)
    (a : Affine F) (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0)
    (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0)) :
    Function.Injective ((actualFibreQuotientHomCochain31 s J).d 0) :=
  (injective_iff_map_eq_zero _).mpr (actualFibreQuotientHomCochain_zeroCycle_eq_zero31 s a J ι hι h₀)

#print axioms actualFibreQuotientHomCochain_zeroCycle_eq_zero31
#print axioms actualFibreQuotientHomCochain_zeroD_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
