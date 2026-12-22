import HigherReconstruction.DiagonalBRTVFibreCoextendNativeKernelComparison31

/-! The actual counit permits the positive-degree boundary lift in the
same quotient Hom. Use two exact rows of the given ambient cochain and
equation-divisibility one degree earlier. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomCochain_positiveCycle_boundary31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S) (i : ℤ)
    (h₁ : Function.Exact (J.d i) (J.d (i+1)))
    (h₂ : Function.Exact (J.d (i+1)) (J.d ((i+1)+1)))
    (hJ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J i))
    (z : (actualFibreQuotientHomCochain31 s J).X ((i+1)+1))
    (hz : (actualFibreQuotientHomCochain31 s J).d ((i+1)+1) z = 0) :
    ∃ v : (actualFibreQuotientHomCochain31 s J).X (i+1),
      (actualFibreQuotientHomCochain31 s J).d (i+1) v = z := by
  let E := actualFibreQuotientHomRestrictedCochain31 s J
  let e := actualFibreQuotientHomEvalOneChain31 s J
  let m := actualAmbientEquationCochainMap31 F J
  have hz' : E.d ((i+1)+1) z = 0 := hz
  have hdZ : J.d ((i+1)+1) (e.app ((i+1)+1) z) = 0 :=
    (e.comm ((i+1)+1) z).trans
      ((congrArg (e.app (((i+1)+1)+1)) hz').trans (map_zero (e.app (((i+1)+1)+1))))
  have hZK : e.app ((i+1)+1) z ∈ LinearMap.ker (J.d ((i+1)+1)) :=
    (show e.app ((i+1)+1) z ∈ LinearMap.ker (J.d ((i+1)+1)) ↔
      J.d ((i+1)+1) (e.app ((i+1)+1) z) = 0 from LinearMap.mem_ker).mpr hdZ
  have hZR : e.app ((i+1)+1) z ∈ LinearMap.range (J.d (i+1)) := by
    rw [← LinearMap.exact_iff.mp h₂]
    exact hZK
  obtain ⟨x, hx⟩ := hZR
  have hFx : J.d (i+1) (m.app (i+1) x) = 0 :=
    (m.comm (i+1) x).trans ((congrArg (m.app ((i+1)+1)) hx).trans
      (actualFibreQuotientHomEvalOne_kill31 s J ((i+1)+1) z))
  have hXK : m.app (i+1) x ∈ LinearMap.ker (J.d (i+1)) :=
    (show m.app (i+1) x ∈ LinearMap.ker (J.d (i+1)) ↔
      J.d (i+1) (m.app (i+1) x) = 0 from LinearMap.mem_ker).mpr hFx
  have hXR : m.app (i+1) x ∈ LinearMap.range (J.d i) := by
    rw [← LinearMap.exact_iff.mp h₁]
    exact hXK
  obtain ⟨y, hy⟩ := hXR
  have honto : Function.Surjective (m.app i) :=
    (actualFibreQuotientHomCochain_shortExactData31 s a J i hJ).2.2
  obtain ⟨w, hw⟩ := honto y
  have hmw : m.app (i+1) (J.d i w) = m.app (i+1) x :=
    (m.comm i w).symm.trans ((congrArg (J.d i) hw).trans hy)
  let x' := x-J.d i w
  have hFx' : m.app (i+1) x' = 0 :=
    ((m.app (i+1)).map_sub x (J.d i w)).trans (sub_eq_zero.mpr hmw.symm)
  obtain ⟨v, hv⟩ := actualFibreQuotientHomEvalOne_hits31 s J (i+1) x' hFx'
  have hdx' : J.d (i+1) x' = e.app ((i+1)+1) z := calc
    _ = J.d (i+1) x - J.d (i+1) (J.d i w) := (J.d (i+1)).map_sub x (J.d i w)
    _ = J.d (i+1) x := by rw [J.dd i w, sub_zero]
    _ = _ := hx
  have hc : e.app ((i+1)+1) (E.d (i+1) v) = e.app ((i+1)+1) z :=
    (e.comm (i+1) v).symm.trans ((congrArg (J.d (i+1)) hv).trans hdx')
  exact ⟨v, actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J ((i+1)+1)) hc⟩

theorem actualFibreQuotientHomCochain_positiveExact31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S) (i : ℤ)
    (h₁ : Function.Exact (J.d i) (J.d (i+1)))
    (h₂ : Function.Exact (J.d (i+1)) (J.d ((i+1)+1)))
    (hJ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J i)) :
    Function.Exact ((actualFibreQuotientHomCochain31 s J).d (i+1))
      ((actualFibreQuotientHomCochain31 s J).d ((i+1)+1)) := by
  let E := actualFibreQuotientHomCochain31 s J
  apply LinearMap.exact_iff.mpr
  ext z
  change E.d ((i+1)+1) z = 0 ↔ ∃ v, E.d (i+1) v = z
  constructor
  · exact actualFibreQuotientHomCochain_positiveCycle_boundary31 s a J i h₁ h₂ hJ z
  · rintro ⟨v, rfl⟩
    exact E.dd (i+1) v

theorem actualFibreQuotientHomCochain_dOne_dTwo_exact31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (h₂ : Function.Exact (J.d (0+1)) (J.d ((0+1)+1)))
    (hJ : CategoryTheory.Injective (actualAmbientModuleCatAt31 J 0)) :
    Function.Exact ((actualFibreQuotientHomCochain31 s J).d (0+1))
      ((actualFibreQuotientHomCochain31 s J).d ((0+1)+1)) :=
  actualFibreQuotientHomCochain_positiveExact31 s a J 0 h₁ h₂ hJ

#print axioms actualFibreQuotientHomCochain_positiveCycle_boundary31
#print axioms actualFibreQuotientHomCochain_positiveExact31
#print axioms actualFibreQuotientHomCochain_dOne_dTwo_exact31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
