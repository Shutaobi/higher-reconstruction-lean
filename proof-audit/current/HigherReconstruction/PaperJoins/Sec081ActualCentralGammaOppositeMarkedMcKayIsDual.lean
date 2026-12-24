import HigherReconstruction.PaperJoins.Sec081OriginalCentralGammaFromIndependentMarkedEnd
import HigherReconstruction.D5GeoMcKayDualMark

/-! Karmazyn's convention is opposite. On a reflexive McKay module N,
the actual Γ-module in this convention is its dual, not N. The literal
free summand is recovered again, with the transpose rank-one projector. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory MulOpposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem originalCentralGammaForOppositeMarkedMcKay81 {Y : Scheme.{u}} {S N : Type u}
    [CommRing S] [AddCommGroup N] [Module S N] [Module.IsReflexive S N]
    (b : S →+* chartRing (⊤ : Y.Opens)) {V : Y.Modules}
    (p : V ⟶ nativeStructureModule Y) (j : nativeStructureModule Y ⟶ V) (split : j ≫ p = 𝟙 _)
    (l : N →ₗ[S] S) (v : N) (lv : l v = 1)
    (ψ : letI := nativeActualGlobalEndBaseAlgebra b V; CategoryTheory.End V ≃ₐ[S] (Module.End S N)ᵐᵒᵖ)
    (mark : ψ (CategoryTheory.End.of (p ≫ j)) = op (originalMarkedRankOneOp81 l v)) :
    letI := nativeActualGlobalSectionBaseModule b V
    ∃ E : NativeActualGlobalSections V ≃ₗ[S] Module.Dual S N,
      E (originalFreeUnitVector81 j) = l ∧
      (∀ (g : CategoryTheory.End V) (x : NativeActualGlobalSections V) (n : N),
        E (nativeActualGlobalEndPush b V g x) n = (E x) ((ψ g).unop n)) ∧
      Function.Bijective (nativeActualGlobalEndPush b V) := by
  letI := nativeActualGlobalEndBaseAlgebra b V
  letI := nativeActualGlobalSectionBaseModule b V
  let φ := ψ.trans (dualEnd (S := S) (X := N))
  let ev : Module.Dual S N →ₗ[S] S := LinearMap.applyₗ (R := S) v
  have h : φ (CategoryTheory.End.of (p ≫ j)) = originalMarkedRankOneOp81 ev l := by
    change dualEnd (ψ (CategoryTheory.End.of (p ≫ j))) = _
    rw [mark]
    apply LinearMap.ext
    intro d
    apply LinearMap.ext
    intro n
    change d (l n • v) = d v * l n
    exact (d.map_smul (l n) v).trans (mul_comm _ _)
  obtain ⟨e,he,act,bq⟩ := originalCentralGammaEquivFromIndependentMarkedEnd81 b p j split
    ev l lv φ h
  refine ⟨e,he,?_,bq⟩
  intro g x n
  exact DFunLike.congr_fun (act g x) n

#print axioms originalCentralGammaForOppositeMarkedMcKay81
end HigherReconstruction.D5ActualAffine
end
