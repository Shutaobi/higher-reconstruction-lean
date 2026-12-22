import HigherReconstruction.D5GeoTilting
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-! The categorical endomorphism algebra of the pulled-back object.
The geometric input in degree zero is ordinary separated gluing of
local bundle endomorphisms, not an algebra isomorphism from Γ or a
tilting assumption. In other degrees it is the usual Čech comparison
for a locally free bundle and no negative maps. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Generation
open CategoryTheory CategoryTheory.Limits Cech
universe u v
set_option maxHeartbeats 1400000
variable {R Y Γ : Type u} [CommRing R] [Ring Y] [Algebra R Y]
  [Ring Γ] [Algebra R Γ]
  {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C]

structure LocalRead (T : ℤ → C ⥤ C) (X : C)
    (d₀ : Y →ₗ[R] N 0) (d : ∀ n, N n →ₗ[R] N (n+1)) where
  entry : End X →ₐ[R] Y
  separated : Function.Injective entry
  glue : ∀ y, d₀ y = 0 ↔ ∃ b, entry b = y
  negative : ∀ n : ℤ, n < 0 → Subsingleton (X ⟶ (T n).obj X)
  higher : ∀ n : ℕ, (X ⟶ (T (n+1)).obj X) ≃ positive d₀ d n

variable {T : ℤ → C ⥤ C} {X : C}
    {d₀ : Y →ₗ[R] N 0} {d : ∀ n, N n →ₗ[R] N (n+1)}
    (c : LocalRead T X d₀ d)
    {i : Γ →ₐ[R] Y} (ac : Augmented i.toLinearMap d₀ d)

namespace LocalRead

include ac in
theorem image : i.range = c.entry.range := by
  ext y
  exact (ac.zero y).symm.trans (c.glue y)

def fromSections : Γ ≃ₐ[R] End X :=
  (AlgEquiv.ofInjective i ac.inject).trans
    ((Subalgebra.equivOfEq _ _ (c.image ac)).trans
      (AlgEquiv.ofInjective c.entry c.separated).symm)

theorem fromSections_apply (x : Γ) :
    c.entry (c.fromSections ac x) = i x := by
  have h := (AlgEquiv.ofInjective c.entry c.separated).apply_symm_apply
    (Subalgebra.equivOfEq _ _ (c.image ac) (i.rangeRestrict x))
  exact congrArg Subtype.val h

theorem marked_original (x : Γ) (f : End X) (mark : c.entry f = i x) :
    c.fromSections ac x = f := c.separated ((c.fromSections_apply ac _).trans mark.symm)

include c ac in
theorem tilts_here (gen : Detects T X) : Tilts T X :=
  tilts gen ac c.negative c.higher

#print axioms image
#print axioms fromSections_apply
#print axioms marked_original
#print axioms tilts_here
end LocalRead
end HigherReconstruction.D5Contact.Formal.Geometry.Generation
