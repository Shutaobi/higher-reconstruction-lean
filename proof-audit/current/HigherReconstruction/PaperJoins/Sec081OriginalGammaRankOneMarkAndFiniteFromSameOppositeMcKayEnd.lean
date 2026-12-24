import HigherReconstruction.PaperJoins.Sec081ActualCentralGammaOppositeMarkedMcKayIsDual
import HigherReconstruction.PaperJoins.Sec081OriginalSectionsThroughFreeProjector

/-! Recover the literal rank-one action on the actual global
sections from the same marked opposite McKay End dictionary.
No second module identification or second action-square is
assumed. Finiteness of the actual Γ follows from finite End
by the actual free-column section construction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory MulOpposite
universe u
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 1200000
variable {Y : Scheme.{u}} {R N : Type u} [CommRing R] [AddCommGroup N]
  [Module R N] [Module.IsReflexive R N]
variable (a : R→+*chartRing (⊤ : Y.Opens)) {V : Y.Modules}
variable (j : nativeStructureModule Y⟶V) (p : V⟶nativeStructureModule Y) (split : j≫p=𝟙 _)
variable (l : N→ₗ[R]R) (v : N) (lv : l v=1)
variable (ψ : letI := nativeActualGlobalEndBaseAlgebra a V
  End V≃ₐ[R](Module.End R N)ᵐᵒᵖ)
variable (mark : ψ (End.of (p≫j))=op (originalMarkedRankOneOp81 l v))

include split l v lv ψ mark in
theorem originalActualGammaNaturalRankOneAndFiniteFromSameMarkedOpposite81
    (finiteEnd : letI := nativeActualGlobalEndBaseAlgebra a V; Module.Finite R (End V)) :
    letI := nativeActualGlobalEndBaseAlgebra a V
    letI := nativeActualGlobalSectionBaseModule a V
    ∃ ℓ : NativeActualGlobalSections V→ₗ[R]R,
      ℓ (originalFreeUnitVector81 j)=1 ∧
      Function.Bijective (nativeActualGlobalEndPush a V) ∧
      nativeActualGlobalEndPush a V (End.of (p≫j))=originalMarkedRankOneOp81 ℓ (originalFreeUnitVector81 j) ∧
      Module.Finite R (NativeActualGlobalSections V) := by
  letI := nativeActualGlobalEndBaseAlgebra a V
  letI := nativeActualGlobalSectionBaseModule a V
  letI := finiteEnd
  obtain ⟨e,eu,act,bq⟩ := originalCentralGammaForOppositeMarkedMcKay81 a p j split l v lv ψ mark
  let u := originalFreeUnitVector81 j
  let ev : Module.Dual R N→ₗ[R]R := LinearMap.applyₗ (R:=R) v
  let ℓ := ev.comp e.toLinearMap
  have unit : ℓ u=1 := by
    change e u v=1
    rw [show e u=l from eu]
    exact lv
  have rmark : nativeActualGlobalEndPush a V (End.of (p≫j))=originalMarkedRankOneOp81 ℓ u := by
    apply LinearMap.ext
    intro x
    apply e.injective
    apply LinearMap.ext
    intro n
    calc
      _ = e x ((ψ (End.of (p≫j))).unop n) := act _ x n
      _ = e x (l n • v) := congrArg (fun F : (Module.End R N)ᵐᵒᵖ => e x (F.unop n)) mark
      _ = l n * e x v := (e x).map_smul (l n) v
      _ = e x v * l n := mul_comm _ _
      _ = ℓ x * e u n := by rw [eu]; rfl
      _ = e (originalMarkedRankOneOp81 ℓ u x) n := by
        change _=e (ℓ x • u) n
        rw [e.map_smul]
        rfl
  let E : End V→ₗ[R]NativeActualGlobalSections V :=
    (LinearMap.applyₗ (R:=R) u).comp (nativeActualGlobalEndPush a V).toLinearMap
  have sur : Function.Surjective E := fun x =>
    ⟨nativeActualOriginalGlobalSectionColumn a p x,nativeActualOriginalGlobalSectionColumn_reads a p j split x⟩
  exact ⟨ℓ,unit,bq,rmark,Module.Finite.of_surjective E sur⟩

#print axioms originalActualGammaNaturalRankOneAndFiniteFromSameMarkedOpposite81
end HigherReconstruction.D5ActualAffine
end
