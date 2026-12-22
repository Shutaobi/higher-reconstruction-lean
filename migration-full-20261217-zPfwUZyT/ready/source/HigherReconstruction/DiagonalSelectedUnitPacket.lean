import HigherReconstruction.DiagonalSelectedStrictSources
import HigherReconstruction.DiagonalSelectedFullPacket
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
universe u v w z q r
variable {k₀ : Type u} {k : Type v} {K : Type*} [Field k₀] [Field k] [Field K]
  {A : Type w} {O : Type z} {N : ℕ} {I : Type q} {I' : Type r}
  [Fintype I] [Fintype I'] {F₀ F₁ : ℤ → Type}
  {H : Incidence A O} {e t : O}

/-- Read the strict objectwise conditions after the actual common descent.
Both diagonal anchor arrows and both original full Koszul arrows use the
one pair of maps i,j. This does not choose new model rows. -/
theorem all_units_after (i : k₀ →+* k) (j : k₀ →+* K)
    (P : AnchoredArrow k₀ A (Sigma F₀) H e)
    (R : ChosenGenerator k₀ A (Sigma F₁) N H t)
    (S : SideData k₀ I false F₀) (T : SideData k₀ I' false F₁)
    (g : A → ℤ) (unit : O → A) (u₀ : Sigma F₀) (u₁ : Sigma F₁)
    (v₀ : HomLabel H e e) (v₁ : HomLabel H t t)
    (w : Objectwise H g unit (R.change i).base)
    (s₀ : StrictMinimal (susp F₀) u₀ (P.change i).source)
    (s₁ : StrictMinimal (susp F₁) u₁ (R.change i).source)
    (a₀ : Strict u₀ v₀ (P.change i).arrow) (a₁ : Strict u₁ v₁ (R.change i).arrow)
    (uS : UnitRows u₀ (S.change i).out) (uT : UnitRows u₁ (T.change i).out) :
    Objectwise H g unit (R.change j).base ∧
    StrictMinimal (susp F₀) u₀ (P.change j).source ∧
    StrictMinimal (susp F₁) u₁ (R.change j).source ∧
    Strict u₀ v₀ (P.change j).arrow ∧ Strict u₁ v₁ (R.change j).arrow ∧
    UnitRows u₀ (S.change j).out ∧ UnitRows u₁ (T.change j).out := by
  obtain ⟨l,r'⟩ := strict_two_anchors i j R P u₀ u₁ v₀ v₁ a₀ a₁
  exact ⟨(objectwise_iff j H g unit R.base).mpr ((objectwise_iff i H g unit R.base).mp w),
    (strictMinimal_change j (susp F₀) u₀ P.source).mpr ((strictMinimal_change i (susp F₀) u₀ P.source).mp s₀),
    (strictMinimal_change j (susp F₁) u₁ R.source).mpr ((strictMinimal_change i (susp F₁) u₁ R.source).mp s₁),
    l,r',(S.strict_change u₀ j).mpr ((S.strict_change u₀ i).mp uS),
    (T.strict_change u₁ j).mpr ((T.strict_change u₁ i).mp uT)⟩

#print axioms all_units_after
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
