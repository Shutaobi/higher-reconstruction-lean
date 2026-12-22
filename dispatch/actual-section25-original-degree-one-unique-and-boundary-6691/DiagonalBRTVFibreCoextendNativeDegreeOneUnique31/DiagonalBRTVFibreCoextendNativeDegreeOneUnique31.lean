import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneRead31

/-! Two lifts of the very same degree-one coextension element produce
the same element of the actual fibre, along the original augmentation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_unique31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (hι : Function.Injective ι) (h₀ : Function.Exact ι (J.d 0))
    {z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))} {r r' : R}
    (hr : actualFibreCoextendDegreeOneRead31 s J ι z r)
    (hr' : actualFibreCoextendDegreeOneRead31 s J ι z r') : r = r' := by
  obtain ⟨x, c, hx, hcx, hcπ⟩ := hr
  obtain ⟨y, b, hy, hby, hbπ⟩ := hr'
  have hxy : J.d 0 (x-y) = 0 :=
    ((J.d 0).map_sub x y).trans (sub_eq_zero.mpr (hx.trans hy.symm))
  have hk : x-y ∈ LinearMap.ker (J.d 0) :=
    (show x-y ∈ LinearMap.ker (J.d 0) ↔ J.d 0 (x-y) = 0 from LinearMap.mem_ker).mpr hxy
  have he : LinearMap.ker (J.d 0) = LinearMap.range ι := LinearMap.exact_iff.mp h₀
  have hRan : x-y ∈ LinearMap.range ι := by
    rw [← he]
    exact hk
  obtain ⟨t, ht⟩ := hRan
  have hcoeff : c-b = F*t := hι (calc
    ι (c-b) = ι c - ι b := ι.map_sub c b
    _ = F • x - F • y := congrArg₂ (fun a a' : J.X 0 => a-a') hcx.symm hby.symm
    _ = F • (x-y) := (smul_sub F x y).symm
    _ = F • ι t := congrArg (fun q : J.X 0 => F • q) ht.symm
    _ = ι (F*t) := (ι.map_smul F t).symm)
  have hkill : s.π (c-b) = 0 := by
    rw [hcoeff, map_mul, s.kill, zero_mul]
  have hq : s.π c = s.π b := sub_eq_zero.mp ((map_sub s.π c b).symm.trans hkill)
  exact hcπ.symm.trans (hq.trans hbπ)

#print axioms actualFibreCoextendDegreeOneRead_unique31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
