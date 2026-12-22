import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneRead31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeKernelComparison31

/-! Exact detection of the original R-cochain boundary by a read of
zero. The two separate directions use the existing same-π counit and
the kernel of the actual quotient, with no derived identification. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreCoextendDegreeOneBoundary31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))) : Prop :=
  ∃ w : (actualFibreQuotientHomCochain31 s J).X 0,
    (actualFibreQuotientHomCochain31 s J).d 0 w =
      (show (actualFibreQuotientHomCochain31 s J).X (0+1) from z)

theorem actualFibreCoextendDegreeOneRead_zero_of_boundary31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0)
    {z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))}
    (h : actualFibreCoextendDegreeOneBoundary31 s J z) :
    actualFibreCoextendDegreeOneRead31 s J ι z (0 : R) := by
  obtain ⟨w, hw⟩ := h
  let e := actualFibreQuotientHomEvalOneChain31 s J
  have hw' : (actualFibreQuotientHomRestrictedCochain31 s J).d 0 w = z := hw
  have hd : J.d 0 (e.app 0 w) = e.app (0+1) z :=
    (e.comm 0 w).trans (congrArg (e.app (0+1)) hw')
  have hF : F • e.app 0 w = 0 := actualFibreQuotientHomEvalOne_kill31 s J 0 w
  exact ⟨e.app 0 w, 0, hd, hF.trans (map_zero ι).symm, s.π.map_zero⟩

theorem actualFibreCoextendDegreeOneBoundary_of_zero_read31 (s : Fibre k R F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    {z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))}
    (h : actualFibreCoextendDegreeOneRead31 s J ι z (0 : R)) :
    actualFibreCoextendDegreeOneBoundary31 s J z := by
  obtain ⟨x, c, hx, hF, hc⟩ := h
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp ((s.eq_zero c).mp hc)
  have hFι : F • x = F • ι b :=
    hF.trans ((congrArg ι hb).trans (ι.map_smul F b))
  have hFdiff : F • (x-ι b) = 0 := (smul_sub F x (ι b)).trans (sub_eq_zero.mpr hFι)
  obtain ⟨w, hw⟩ := actualFibreQuotientHomEvalOne_hits31 s J 0 (x-ι b) hFdiff
  have he : LinearMap.ker (J.d 0) = LinearMap.range ι := LinearMap.exact_iff.mp h₀
  have hιKer : ι b ∈ LinearMap.ker (J.d 0) := by
    rw [he]
    exact ⟨b, rfl⟩
  have hιZero : J.d 0 (ι b) = 0 :=
    (show ι b ∈ LinearMap.ker (J.d 0) ↔ J.d 0 (ι b) = 0 from LinearMap.mem_ker).mp hιKer
  let e := actualFibreQuotientHomEvalOneChain31 s J
  have hcompare : e.app (0+1) ((actualFibreQuotientHomRestrictedCochain31 s J).d 0 w) =
      e.app (0+1) z := calc
    _ = J.d 0 (e.app 0 w) := (e.comm 0 w).symm
    _ = J.d 0 (x-ι b) := congrArg (J.d 0) hw
    _ = J.d 0 x := by rw [map_sub, hιZero, sub_zero]
    _ = _ := hx
  have hwz : (actualFibreQuotientHomRestrictedCochain31 s J).d 0 w = z :=
    actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J (0+1)) hcompare
  exact ⟨w, hwz⟩

#print axioms actualFibreCoextendDegreeOneBoundary31
#print axioms actualFibreCoextendDegreeOneRead_zero_of_boundary31
#print axioms actualFibreCoextendDegreeOneBoundary_of_zero_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
