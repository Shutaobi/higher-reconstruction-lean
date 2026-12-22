import HigherReconstruction.DiagonalBRTVLiteralNativeEndZeroLinear21
import HigherReconstruction.DiagonalBRTVLiteralChartFiniteCycleGenerators21
import HigherReconstruction.HHPeriodSupport
import HigherReconstruction.FKVariable
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! At the same literal label with finite degree-zero End, the original
A-valued identity admits an actual degree-minus-one coordinate-power
homotopy. The finite-End premise will be supplied by the same q_R carry,
not by an identification of the transported label with the printed point. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian DiagonalTower DiagonalEnriched
open Characteristic.Upper (idP idP_closed)
open DiagonalClasses (cycles cls cls_eq)
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
local notation "φ₀" => algebraMap k (P k I)

omit [Fintype I] in
private theorem literalNativeEndZeroFiniteOfChart21 (D : Cochain (P k I)) (K : Cochain k)
    (e : letI : Module k (DiagonalClasses.H D 0) := Module.compHom _ φ₀
         DiagonalClasses.H D 0 ≃ₗ[k] DiagonalClasses.H K 0)
    (hf : FiniteDimensional k (DiagonalClasses.H K 0)) :
    letI : Module k (DiagonalClasses.H D 0) := Module.compHom _ φ₀
    FiniteDimensional k (DiagonalClasses.H D 0) := by
  letI : Module k (DiagonalClasses.H D 0) := Module.compHom _ φ₀
  letI : FiniteDimensional k (DiagonalClasses.H K 0) := hf
  exact Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

theorem literalNativeVariablePowerIdentityBoundary21 (Q : Label F)
    (hfin : FiniteDimensional k ((literal φ₀ F).dg.Hom Q Q 0)) :
    ∃ N : ℕ, ∀ i : I, ∃ w : (literalNativeScalarEnd21 Q).X (-1),
      (literalNativeScalarEnd21 Q).d (-1) w =
        ((MvPowerSeries.X i : P k I) ^ N) • idP (castProbe Q) := by
  classical
  let D : Cochain (P k I) := literalNativeScalarEnd21 Q
  let V := DiagonalClasses.H D 0
  letI : Module k V := Module.compHom _ φ₀
  letI : IsScalarTower k (P k I) V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsNoetherianRing (P k I) :=
    FiniteQuotient.Recognition.Periodic.Series.finite_noetherian k I
  letI : Module.Finite (P k I) V := by
    obtain ⟨m,z,_,hz⟩ := literalChartFiniteCycleGenerators21 Q Q 0
    let f : (Fin m → P k I) →ₗ[P k I] V :=
      Fintype.linearCombination (P k I) (fun j => cls D 0 (z j))
    have hf : Function.Surjective f := by
      apply LinearMap.range_eq_top.mp
      change LinearMap.range (Fintype.linearCombination (P k I) (fun j => cls D 0 (z j))) = ⊤
      rw [Fintype.range_linearCombination]
      exact hz
    exact Module.Finite.of_surjective f hf
  have hV : FiniteDimensional k V :=
    literalNativeEndZeroFiniteOfChart21 D ((literal φ₀ F).dg.hom Q Q)
      (literalNativeEndZeroLinear21 Q) hfin
  obtain ⟨N,hN⟩ := HigherReconstruction.Periodic.Support.power_of_finite (R:=P k I) hV
  refine ⟨N,fun i => ?_⟩
  have hi : (MvPowerSeries.X i : P k I) ∈ IsLocalRing.maximalIdeal (P k I) := by
    rw [← FiniteQuotient.Recognition.Periodic.Series.all_coordinates (K:=k) (J:=I)]
    exact FormalCoordinateErasure.X_mem _ i (Finset.mem_univ i)
  have hAnn : (IsLocalRing.maximalIdeal (P k I)) ^ N ≤ (⊤ : Submodule (P k I) V).annihilator :=
    Submodule.le_annihilator_iff.mpr hN
  let a : P k I := (MvPowerSeries.X i : P k I) ^ N
  let one : cycles D 0 := ⟨idP (castProbe Q),idP_closed (castProbe Q)⟩
  have hz : a • cls D 0 one = 0 :=
    Submodule.mem_annihilator.mp (hAnn (Ideal.pow_mem_pow hi N)) _ Submodule.mem_top
  have h0 : cls D 0 (a • one) = cls D 0 (0 : cycles D 0) := by
    rw [map_smul,map_zero]
    exact hz
  have hb := (cls_eq (a • one) (0 : cycles D 0)).mp h0
  change a • idP (castProbe Q) - (0 : D.X 0) ∈ boundaries D 0 at hb
  rw [sub_zero] at hb
  exact (boundary_at (D:=D) (n:=(-1:ℤ)) _).mp hb

#print axioms literalNativeVariablePowerIdentityBoundary21

end HigherReconstruction.PointRecovery.Morita.Z2
end
