import HigherReconstruction.FixedPhi

/-! Package an already identified function as a normalized algebraic
Hochschild cocycle without unfolding a concrete coefficient chart. -/
noncomputable section
namespace HigherReconstruction.FixedPhi.Actions

variable {k C A M : Type*} [Field k] [CommRing C] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module C M] [SMulCommClass C k M]
  (a : Actions k C A M)

def literalCopyCycle31 (m : a.cycles) (f : A → A → A → M)
    (h : ∀ x y z, f x y z = m.val x y z) : a.cycles := by
  have e : f = m.val := funext fun x => funext fun y => funext fun z => h x y z
  exact ⟨f, e.symm ▸ m.property⟩

theorem literalCopyCycle_read31 (m : a.cycles) (f : A → A → A → M)
    (h : ∀ x y z, f x y z = m.val x y z) (x y z : A) :
    (a.literalCopyCycle31 m f h).val x y z = f x y z := rfl

theorem literalCopyCycle_eq31 (m : a.cycles) (f : A → A → A → M)
    (h : ∀ x y z, f x y z = m.val x y z) :
    a.literalCopyCycle31 m f h = m :=
  Subtype.ext (funext fun x => funext fun y => funext fun z => h x y z)

#print axioms literalCopyCycle_read31
#print axioms literalCopyCycle_eq31
end HigherReconstruction.FixedPhi.Actions
end
