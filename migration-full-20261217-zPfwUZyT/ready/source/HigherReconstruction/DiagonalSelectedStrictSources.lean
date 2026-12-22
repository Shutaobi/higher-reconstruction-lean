import HigherReconstruction.DiagonalSelectedObjectwise
import HigherReconstruction.DiagonalSelectedFullUnits
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation
universe u v w
variable {k : Type u} {K : Type v} [Field k] [Field K] {A : Type w}

/-- A one-object minimal source uses the same suspended unit convention
whether its geometric realization is the full Koszul end or a diagonal
corner of the tagged common category. -/
abbrev StrictMinimal (g : A → ℤ) (u : A) (m : Ops k A) : Prop :=
  Objectwise (O:=Unit) ⟨fun _ => (),fun _ => ()⟩ g (fun _ => u) m

theorem strictMinimal_change (f : k →+* K) (g : A → ℤ) (u : A) (m : Ops k A) :
    StrictMinimal g u (ops f m) ↔ StrictMinimal g u m :=
  objectwise_iff f _ g _ m

theorem strictMinimal_intro (g : A → ℤ) (u : A) (m : Ops k A)
    (hm : Minimal g m) (gu : g u = -1)
    (lu : ∀ a, m [u,a] = Finsupp.single a (-1))
    (ru : ∀ a, m [a,u] = Finsupp.single a (koszulSign k (g a)))
    (vu : ∀ w, u ∈ w → w.length ≠ 2 → m w = 0) :
    StrictMinimal g u m := by
  refine ⟨hm,fun _ => rfl,fun _ => rfl,fun _ => gu,?_,?_,lu,ru,?_⟩
  · intro w x y path a ha
    cases x; cases y; exact ⟨rfl,rfl⟩
  · intro w bad
    exfalso
    apply bad
    clear bad
    refine ⟨(),(),?_⟩
    induction w with
    | nil => exact .nil ()
    | cons a w ih => exact .cons rfl rfl ih
  · rintro w ⟨_,hw⟩ hn
    exact vu w hw hn

#print axioms strictMinimal_change
#print axioms strictMinimal_intro
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
