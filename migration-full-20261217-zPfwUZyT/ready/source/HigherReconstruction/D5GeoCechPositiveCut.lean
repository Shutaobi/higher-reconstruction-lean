import HigherReconstruction.HAExact

/-! Positive-degree acyclicity on the literal reduced Čech row, distinct
from the degree-zero multiplicative comparison. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time

universe u
variable {R P Q L W P' Q' L' : Type u} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup L] [Module R L]
  [AddCommGroup W] [Module R W]
  [AddCommGroup P'] [Module R P'] [AddCommGroup Q'] [Module R Q'] [AddCommGroup L'] [Module R L']
  {t : R} {d : P →ₗ[R] Q} {g : Q →ₗ[R] L}
  (k : L →ₗ[R] W)
  (eP : Mod t P ≃ₗ[R] P') (eQ : Mod t Q ≃ₗ[R] Q') (eL : Mod t L ≃ₗ[R] L')
  (d' : P' →ₗ[R] Q') (g' : Q' →ₗ[R] L')
  (hd : ∀ x, eQ (cut t d x) = d' (eP x))
  (hg : ∀ y, eL (cut t g y) = g' (eQ y))

include eP eQ eL hd hg in
/-- The maps are those on the actual restricted charts: the two
compatibilities are tested on classes of cochains, not at cohomology. -/
theorem exact_cut_read (h : Function.Exact d g) (h₂ : Function.Exact g k) (reg : Regular t W) :
    Function.Exact d' g' := by
  intro y
  obtain ⟨z,rfl⟩ := eQ.surjective y
  constructor
  · intro hz
    have hcut : cut t g z = 0 := by
      apply eL.injective
      rw [hg,hz,map_zero]
    obtain ⟨x,hx⟩ := (exact_cut h h₂ reg z).mp hcut
    exact ⟨eP x,(hd x).symm.trans (congrArg eQ hx)⟩
  · rintro ⟨x,hx⟩
    obtain ⟨w,rfl⟩ := eP.surjective x
    have hz : cut t d w = z := eQ.injective ((hd w).trans hx)
    have hcut := exact_cut h h₂ reg z
    rw [← hg,hcut.mpr ⟨w,hz⟩,map_zero]

include eP eQ eL hd hg in
/-- Every degree-one cocycle on the reduced cover has a degree-zero
primitive on that cover. Use P=C⁰, Q=C¹, L=C², W=C³ and t native. -/
theorem positive_cycle_boundary (h : Function.Exact d g) (h₂ : Function.Exact g k)
    (reg : Regular t W)
    (x : LinearMap.ker g') : ∃ y : P', d' y = x.val :=
  (exact_cut_read k eP eQ eL d' g' hd hg h h₂ reg x.val).mp x.property

#print axioms exact_cut_read
#print axioms positive_cycle_boundary
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
