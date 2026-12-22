import HigherReconstruction.DiagonalBRTVFibreCoextendNativeCochainRow31

/-! The same restricted quotient Hom-cochain compares to the existing
native fibre of equation multiplication by the actual evaluation map.
The project tail is the un-signed reindexing J^{n+1}. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

theorem actualFibreQuotientHomEvalOne_hits31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (n : ℤ) (y : J.X n) (h : (actualAmbientEquationCochainMap31 F J).app n y = 0) :
    ∃ x, (actualFibreQuotientHomEvalOneChain31 s J).app n x = y := by
  let T := actualAmbientModuleCatAt31 J n
  let m := LinearMap.lsmul S T F
  have hk : y ∈ LinearMap.ker m :=
    (show y ∈ LinearMap.ker m ↔ m y = 0 from LinearMap.mem_ker).mpr h
  have hr : y ∈ LinearMap.range (actualFibreCoextendEvalOne31 s T) := by
    rw [actualFibreCoextendEvalOne_range31 s T]
    exact hk
  exact hr

theorem actualFibreQuotientHomEvalOne_kill31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (n : ℤ) (x : (actualFibreQuotientHomRestrictedCochain31 s J).X n) :
    (actualAmbientEquationCochainMap31 F J).app n
      ((actualFibreQuotientHomEvalOneChain31 s J).app n x) = 0 := by
  let T := actualAmbientModuleCatAt31 J n
  let e := actualFibreCoextendEvalOne31 s T
  let m := LinearMap.lsmul S T F
  have hk : e x ∈ LinearMap.ker m := by
    change e x ∈ LinearMap.ker (LinearMap.lsmul S T F)
    rw [← actualFibreCoextendEvalOne_range31 s T]
    exact ⟨x, rfl⟩
  exact (show e x ∈ LinearMap.ker m ↔ m (e x) = 0 from LinearMap.mem_ker).mp hk

def actualFibreQuotientHomKernelFibreMap31 (s : Fibre k R F) (J : Cochain.{u,u} S) :
    Chain (_root_.HigherReconstruction.DiagonalTower.tail (actualFibreQuotientHomRestrictedCochain31 s J))
      (fiber (actualAmbientEquationCochainMap31 F J)) :=
  intoFiber (actualFibreQuotientHomEvalOneChain31 s J)
    (actualAmbientEquationCochainMap31 F J) (actualFibreQuotientHomEvalOne_kill31 s J)

theorem actualFibreQuotientHomKernelFibreMap_quasi31 [Fintype I]
    (s : Fibre k R F) (a : Affine F) (J : Cochain.{u,u} S)
    (h : ∀ n, CategoryTheory.Injective (actualAmbientModuleCatAt31 J n)) :
    Quasi (actualFibreQuotientHomKernelFibreMap31 s J) :=
  intoFiber_quasi (actualFibreQuotientHomEvalOneChain31 s J)
    (actualAmbientEquationCochainMap31 F J) (actualFibreQuotientHomEvalOne_kill31 s J)
    (fun n => actualFibreCoextendEvalOne_injective31 s (actualAmbientModuleCatAt31 J n))
    (actualFibreQuotientHomEvalOne_hits31 s J)
    (fun n => (actualFibreQuotientHomCochain_shortExactData31 s a J n (h n)).2.2)

#print axioms actualFibreQuotientHomEvalOne_hits31
#print axioms actualFibreQuotientHomEvalOne_kill31
#print axioms actualFibreQuotientHomKernelFibreMap31
#print axioms actualFibreQuotientHomKernelFibreMap_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
