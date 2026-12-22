import HigherReconstruction.HHBarSmithPackCuts
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
/-! When the marked input absorbs the full initial or terminal
word, the two terms are exactly the two endpoint actions. -/
theorem chop_ends {w : List A} (n : w ≠ []) (f g : List A → List A → U)
    (left : ∀ r, g [] r = 0) (right : ∀ l, g l [] = 0)
    (mid : ∀ l r, l ≠ [] → r ≠ [] → f l r = g l r) :
    chop w f = f [] w + f w [] + chop w g := by
  cases w with
  | nil => contradiction
  | cons a t =>
    have h : ((BarCoderivation.middle a t).map (fun p => f p.1 p.2)) =
         ((BarCoderivation.middle a t).map (fun p => g p.1 p.2)) := by
      apply List.map_congr_left
      rintro ⟨l,r⟩ h
      obtain ⟨⟨u,v⟩,p,e⟩ := List.mem_map.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact mid _ _ (by simp) (skipFinal_nonempty p)
    simp only [chop,splits_ends,List.map_cons,List.map_append,List.map_nil,
      List.sum_cons,List.sum_append,List.sum_nil,h,left,right,add_zero,zero_add]
    ac_rfl

#print axioms chop_ends
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
