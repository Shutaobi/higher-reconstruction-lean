import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneKernel31
import HigherReconstruction.DiagonalTowerComplex
import Mathlib.Algebra.Exact

/-! A closed degree-one value of the actual coextension has a concrete
read in the same quotient. This uses the supplied original ambient
augmentation and its actual two low-degree exactness equations. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

def actualFibreCoextendDegreeOneRead31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0)
    (z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1)))) (r : R) : Prop :=
  ∃ x : J.X 0, ∃ c : S,
    J.d 0 x = actualFibreCoextendEvalOne31 s (ModuleCat.of S (J.X (0+1))) z ∧
    F • x = ι c ∧ s.π c = r

theorem actualFibreCoextendDegreeOneRead_exists31 (s : Fibre k R F) (J : Cochain.{u,u} S)
    (ι : S →ₗ[S] J.X 0) (h₀ : Function.Exact ι (J.d 0))
    (h₁ : Function.Exact (J.d 0) (J.d (0+1)))
    (z : actualFibreCoextendRestricted31 s (ModuleCat.of S (J.X (0+1))))
    (hz : J.d (0+1) (actualFibreCoextendEvalOne31 s (ModuleCat.of S (J.X (0+1))) z) = 0) :
    ∃ r : R, actualFibreCoextendDegreeOneRead31 s J ι z r := by
  let T := ModuleCat.of S (J.X (0+1))
  let e := actualFibreCoextendEvalOne31 s T
  have hzKer : e z ∈ LinearMap.ker (J.d (0+1)) :=
    (show e z ∈ LinearMap.ker (J.d (0+1)) ↔ J.d (0+1) (e z) = 0 from LinearMap.mem_ker).mpr hz
  have h₁eq : LinearMap.ker (J.d (0+1)) = LinearMap.range (J.d 0) :=
    LinearMap.exact_iff.mp h₁
  have hzRan : e z ∈ LinearMap.range (J.d 0) := by
    rw [← h₁eq]
    exact hzKer
  obtain ⟨x, hx⟩ := hzRan
  let f := LinearMap.lsmul S T F
  have hzFKer : e z ∈ LinearMap.ker f := by
    change e z ∈ LinearMap.ker (LinearMap.lsmul S T F)
    rw [← actualFibreCoextendEvalOne_range31 s T]
    exact ⟨z, rfl⟩
  have hzF : F • (e z) = 0 :=
    (show e z ∈ LinearMap.ker f ↔ f (e z) = 0 from LinearMap.mem_ker).mp hzFKer
  have hxF : J.d 0 (F • x) = 0 := calc
    _ = F • J.d 0 x := (J.d 0).map_smul F x
    _ = F • e z := congrArg (fun y : J.X (0+1) => F • y) hx
    _ = 0 := hzF
  have hxKer : F • x ∈ LinearMap.ker (J.d 0) :=
    (show F • x ∈ LinearMap.ker (J.d 0) ↔ J.d 0 (F • x) = 0 from LinearMap.mem_ker).mpr hxF
  have h₀eq : LinearMap.ker (J.d 0) = LinearMap.range ι :=
    LinearMap.exact_iff.mp h₀
  have hxRan : F • x ∈ LinearMap.range ι := by
    rw [← h₀eq]
    exact hxKer
  obtain ⟨c, hc⟩ := hxRan
  exact ⟨s.π c, x, c, hx, hc.symm, rfl⟩

#print axioms actualFibreCoextendDegreeOneRead31
#print axioms actualFibreCoextendDegreeOneRead_exists31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
