import HigherReconstruction.HBSlot

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
universe u
variable {R Γ P Q : Type u} [CommRing R] [Ring Γ] [Ring P]
  [Algebra R Γ] [Algebra R P] [AddCommGroup Q] [Module R Q]

theorem cutSandwichNatural22 (t : R) (ι : Γ →ₐ[R] P) (a b : Γ)
    (w : Mod t Γ) :
    cut t (sandwich R (ι a) (ι b)) (cut t ι.toLinearMap w) =
      cut t ι.toLinearMap (cut t (sandwich R a b) w) := by
  obtain ⟨y, rfl⟩ := onto t Γ w
  simp only [cut_apply, sand_apply, map_mul, AlgHom.toLinearMap_apply]

/-- The genuinely reduced global algebra block, *not* a locally defined
  McKay module, maps isomorphically to the actual central Cech column. -/
def globalFixedColumnEquiv22 (t : R) (ι : Γ →ₐ[R] P) (d : P →ₗ[R] Q)
    (zi : Function.Injective (cut t ι.toLinearMap))
    (zr : Function.Exact (cut t ι.toLinearMap) (cut t d))
    (a b : Γ) :
    LinearMap.ker (cut t (sandwich R a b) - LinearMap.id) ≃ₗ[R]
      column t d (ι a) (ι b) := by
  let F := LinearMap.ker (cut t (sandwich R a b) - LinearMap.id)
  let f : F →ₗ[R] column t d (ι a) (ι b) :=
    { toFun := fun x => ⟨cut t ι.toLinearMap x.val, by
        have h := x.property
        change cut t (sandwich R a b) x.val - x.val = 0 at h
        apply (column_mem _).mpr
        refine ⟨zr.apply_apply_eq_zero x.val, ?_⟩
        rw [cutSandwichNatural22, sub_eq_zero.mp h]⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        exact map_add (cut t ι.toLinearMap) x.val y.val
      map_smul' := by
        intro r x
        apply Subtype.ext
        exact map_smul (cut t ι.toLinearMap) r x.val }
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply zi
    exact congrArg (fun z : column t d (ι a) (ι b) => z.val) h
  · intro x
    obtain ⟨hcy, hfx⟩ := (column_mem x.val).mp x.property
    obtain ⟨w, hw⟩ := (zr x.val).mp hcy
    have hwfx : cut t (sandwich R a b) w = w := by
      apply zi
      calc
        _ = cut t (sandwich R (ι a) (ι b)) (cut t ι.toLinearMap w) :=
          (cutSandwichNatural22 t ι a b w).symm
        _ = cut t (sandwich R (ι a) (ι b)) x.val := congrArg _ hw
        _ = x.val := hfx
        _ = _ := hw.symm
    refine ⟨⟨w, ?_⟩, ?_⟩
    · change cut t (sandwich R a b) w - w = 0
      exact sub_eq_zero.mpr hwfx
    · apply Subtype.ext
      exact hw

#print axioms cutSandwichNatural22
#print axioms globalFixedColumnEquiv22
end HigherReconstruction.D5Contact.Formal.Geometry.Cech.Time
end
