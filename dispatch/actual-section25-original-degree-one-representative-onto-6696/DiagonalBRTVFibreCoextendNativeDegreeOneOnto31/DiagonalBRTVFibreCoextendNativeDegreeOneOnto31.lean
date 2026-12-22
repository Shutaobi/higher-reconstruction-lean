import HigherReconstruction.DiagonalBRTVFibreCoextendNativeDegreeOneRead31
import HigherReconstruction.DiagonalBRTVFibreCoextendNativeKernelComparison31
import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneShortExact31

/-! Every element of the original quotient has a closed degree-one
representative for the actual quotient-Hom cochain. Only divisibility in
the supplied ambient injective term and the original augmentation are used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreCoextendDegreeOneRead_onto31 [Fintype I] (s : Fibre k R F) (a : Affine F)
    (J : Cochain.{u,u} S) (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    (hJ₀ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) (r : R) :
    ∃ z : (actualFibreQuotientHomCochain31 s J).X (0+1),
      (actualFibreQuotientHomCochain31 s J).d (0+1) z = 0 ∧
      actualFibreCoextendDegreeOneRead31 s J ι z r := by
  obtain ⟨c, hc⟩ := s.onto r
  let m := actualAmbientEquationCochainMap31 F J
  have hm : Function.Surjective (m.app 0) :=
    (actualFibreCoextendEvalOne_shortExactData31 s a (actualAmbientModuleCatAt31 J 0) hJ₀).2.2
  obtain ⟨x, hx⟩ := hm (ι c)
  have hιKer : ι c ∈ LinearMap.ker (J.d 0) := by
    rw [LinearMap.exact_iff.mp h₀]
    exact ⟨c, rfl⟩
  have hιZero : J.d 0 (ι c) = 0 :=
    (show ι c ∈ LinearMap.ker (J.d 0) ↔ J.d 0 (ι c) = 0 from LinearMap.mem_ker).mp hιKer
  have hxKer : m.app (0+1) (J.d 0 x) = 0 :=
    (m.comm 0 x).symm.trans ((congrArg (J.d 0) hx).trans hιZero)
  obtain ⟨z, hz⟩ := actualFibreQuotientHomEvalOne_hits31 s J (0+1) (J.d 0 x) hxKer
  let e := actualFibreQuotientHomEvalOneChain31 s J
  let E := actualFibreQuotientHomRestrictedCochain31 s J
  have hd : e.app ((0+1)+1) (E.d (0+1) z) = e.app ((0+1)+1) 0 := calc
    _ = J.d (0+1) (e.app (0+1) z) := (e.comm (0+1) z).symm
    _ = J.d (0+1) (J.d 0 x) := congrArg (J.d (0+1)) hz
    _ = 0 := J.dd 0 x
    _ = _ := (map_zero (e.app ((0+1)+1))).symm
  have hclosed : E.d (0+1) z = 0 :=
    actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J ((0+1)+1)) hd
  exact ⟨z, hclosed, x, c, hz.symm, hx, hc⟩

#print axioms actualFibreCoextendDegreeOneRead_onto31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
