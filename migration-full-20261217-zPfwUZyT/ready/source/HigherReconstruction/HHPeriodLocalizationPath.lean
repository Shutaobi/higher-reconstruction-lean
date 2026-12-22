import HigherReconstruction.HHPeriodLocalizationStep

/-!
# Localization of an arbitrary zigzag

All vertices are the actual enhanced categories in the input path.
The extra data are choices of the constructions of Verdier quotient
and split closure, and their universal properties in the directions
of the arrows. In particular there is no commutative square, no common
roof and no pairwise comparison among the chosen models in the input.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat.Path
variable {k : Type u} [Field k] {X Y : World.{u,v} k}

def Models : ∀ {X Y : World.{u,v} k}, Path X Y → DG.Model X.B → DG.Model Y.B → Prop
  | _, _, .forward _ _, a, b => a.Universal b
  | _, _, .symm p, a, b => Models p b a
  | _, _, .comp p q, a, b => ∃ c, Models p a c ∧ Models q c b

theorem localize (p : Path X Y) :
    ∀ (a : DG.Model X.B) (b : DG.Model Y.B), p.Models a b → Nonempty (Path a.Z b.Z) := by
  induction p with
  | forward t e =>
    intro a b h
    obtain ⟨s⟩ := a.step b h t e
    exact ⟨s.path⟩
  | symm p h =>
    intro a b w
    obtain ⟨q⟩ := h b a w
    exact ⟨q.symm⟩
  | comp p q h l =>
    rintro a b ⟨c,s,t⟩
    obtain ⟨r⟩ := h a c s
    obtain ⟨u⟩ := l c b t
    exact ⟨r.comp u⟩

theorem localize_finite (p : Path X Y)
    (a : DG.Model X.B) (b : DG.Model Y.B) (h : p.Models a b) :
    Nonempty (Path a.Z.finite b.Z.finite) := by
  obtain ⟨t⟩ := p.localize a b h
  exact ⟨t.finite⟩

end Cat.Path

end HigherReconstruction.Periodic
