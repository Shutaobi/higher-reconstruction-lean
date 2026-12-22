import HigherReconstruction.DiagonalBRTVLiteral
import HigherReconstruction.DiagonalBRTVLiteralFixedDegreeSlotTensor21
import HigherReconstruction.FKNoeth

/-! Finite generators are represented by cycles of the same A-linear
literal chart, before restriction to k. No other resolution or Hom
complex is used, and no support or boundary assumption is made. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open FormalDiagonalHessian DiagonalTower
open DiagonalClasses (cycles cls exacts)
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] {F : P k I}
variable (Q T : Label F)
local notation "D₀" => Characteristic.Upper.H (castProbe Q) (castProbe T)

theorem literalChartFiniteCycleGenerators21 (n : ℤ) :
    ∃ m : ℕ, ∃ z : Fin m → cycles D₀ n,
      Submodule.span (P k I) (Set.range z) = ⊤ ∧
      Submodule.span (P k I) (Set.range (fun j => cls D₀ n (z j))) = ⊤ := by
  let D : Cochain (P k I) := D₀
  let S : Shape := shape (castProbe Q)
  let U : Shape := shape (castProbe T)
  let E : D.X n ≃ₗ[P k I] (LiteralAllowedEntry21 S U n → P k I) :=
    (equiv (castProbe Q) (castProbe T) n).trans (literalSlotCoordinateEquiv21 S U (P k I) n)
  letI : Fintype (LiteralAllowedEntry21 S U n) := Fintype.ofFinite _
  letI : Module.Finite (P k I) (LiteralAllowedEntry21 S U n → P k I) :=
    Module.Finite.of_basis (Pi.basisFun (P k I) (LiteralAllowedEntry21 S U n))
  letI : Module.Finite (P k I) (D.X n) :=
    Module.Finite.of_surjective E.symm.toLinearMap E.symm.surjective
  letI : IsNoetherianRing (P k I) :=
    FiniteQuotient.Recognition.Periodic.Series.finite_noetherian k I
  letI : IsNoetherian (P k I) (D.X n) := inferInstance
  letI : Module.Finite (P k I) (cycles D n) :=
    Module.Finite.of_injective (cycles D n).subtype Subtype.val_injective
  obtain ⟨m,z,hz⟩ := Module.Finite.exists_fin (R:=P k I) (M:=cycles D n)
  refine ⟨m,z,hz,?_⟩
  change Submodule.span (P k I) (Set.range (fun j => cls D n (z j))) = ⊤
  calc
    _ = (Submodule.span (P k I) (Set.range z)).map (cls D n) := by
      have hRange : Set.range (fun j => cls D n (z j)) = (cls D n) '' Set.range z := by
        ext x
        constructor
        · rintro ⟨j,rfl⟩
          exact ⟨z j,⟨j,rfl⟩,rfl⟩
        · rintro ⟨_,⟨j,rfl⟩,rfl⟩
          exact ⟨j,rfl⟩
      rw [Submodule.map_span,hRange]
    _ = ⊤ := by
      rw [hz,Submodule.map_top]
      exact LinearMap.range_eq_top.mpr ((exacts D n).mkQ_surjective)

#print axioms literalChartFiniteCycleGenerators21

end HigherReconstruction.PointRecovery.Morita.Z2
end
