import HigherReconstruction.HHBCCornerPair
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
open BarTriangular BarCoderivation BarVariation HHBarMap
universe u
variable {k A C O : Type u} [Field k] {H : Incidence A O} {t : O}
  {g : A → ℤ} {a : C → ℤ}
local notation "bdeg" => (g ∘ (Subtype.val : End H t → A))

variable {B : Type u} {J : Incidence B O} {h : B → ℤ}

theorem graded_restrict (f : List A → Letters k B) (hf : HHBarMap.Graded g h f) :
    HHBarMap.Graded (g ∘ Subtype.val) (h ∘ Subtype.val) (rows H J t f) := by
  intro w hn b hb
  rw [← grade_map H t g w]
  refine hf (w.map Subtype.val) (by cases w with | nil => exact (hn rfl).elim | cons _ _ => simp) b.val ?_
  have q : (rows H J t f w) b ≠ 0 := Finsupp.mem_support_iff.mp hb
  exact Finsupp.mem_support_iff.mpr q

/-- The target bar differential in the path comparison is the literal
restriction of the selected whole table. Corner minimality follows from
incidence closure rather than from an independent model of the same H. -/
theorem packet (base : Ops k A) (m : Ops k C)
    (f : List C → Letters k (End H t))
    (e : Letters k C ≃ₗ[k] Letters k (End H t)) (he : unary f = e.toLinearMap)
    (hm : Minimal a m) (whole : Minimal g base) (ends : Closed H H t base)
    (zero : f [] = 0)
    (bar : (expand f).comp (insertionBar a m) =
      (insertionBar bdeg (atObject H t base)).comp (expand f))
    (proj : ∀ i, (project bdeg i).comp (expand f) = (expand f).comp (project a i))
    (backProj : ∀ i, (project a i).comp (expand (HHPrimitive.Anchor.backTerms f e he)) =
      (expand (HHPrimitive.Anchor.backTerms f e he)).comp (project bdeg i)) :
    (fromMinimalPath base m f e).Valid g a :=
  fromMinimalPath_valid base m f e he hm (minimal H t g base ends whole)
    zero bar proj backProj

#print axioms graded_restrict
#print axioms packet
end HigherReconstruction.ContactDescent.Small.SelectedCells.Corner
end
