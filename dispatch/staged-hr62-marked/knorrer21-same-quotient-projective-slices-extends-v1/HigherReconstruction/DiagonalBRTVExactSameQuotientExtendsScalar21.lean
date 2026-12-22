import HigherReconstruction.FASequence

/-! Transport scalar extension to the given top row along two projective
presentations of its very same quotient. The target inclusion is never
replaced. The correction of the composite is factored through the old
kernel using the actual exactness of that row. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
universe u
variable {R A J Aref Jref S : Type u} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup J] [Module R J] [Module.Projective R J]
  [AddCommGroup Aref] [Module R Aref]
  [AddCommGroup Jref] [Module R Jref] [Module.Projective R Jref]
  [AddCommGroup S] [Module R S]

theorem extendsScalar_of_sameTargetProjectiveSlices21
    (top : Slice R A J S) (ref : Slice R Aref Jref S)
    (hRef : ref.Extends R) : top.Extends R := by
  intro ell
  obtain ⟨f,hf⟩ := Module.projective_lifting_property ref.p top.p ref.onto
  obtain ⟨g,hg⟩ := Module.projective_lifting_property top.p ref.p top.onto
  have hf' (x : J) : ref.p (f x) = top.p x := LinearMap.congr_fun hf x
  have hg' (y : Jref) : top.p (g y) = ref.p y := LinearMap.congr_fun hg y
  obtain ⟨k,hk⟩ := top.factor (g.comp ref.i)
    (fun y => (hg' (ref.i y)).trans (ref.zero y))
  obtain ⟨h,hh⟩ := top.factor (LinearMap.id - g.comp f) (fun x => by
    change top.p (x - g (f x)) = 0
    rw [map_sub, hg', hf', sub_self])
  obtain ⟨ell0,hell0⟩ := hRef (ell.comp k)
  refine ⟨ell0.comp f + ell.comp h, ?_⟩
  intro x
  obtain ⟨y,hy⟩ := (ref.exactness (f (top.i x))).mp ((hf' (top.i x)).trans (top.zero x))
  have hhi : h (top.i x) = x - k y := by
    apply top.inj
    calc
      top.i (h (top.i x)) = top.i x - g (f (top.i x)) := hh (top.i x)
      _ = top.i (x - k y) := by rw [map_sub, hk y, LinearMap.comp_apply, hy]
  change ell0 (f (top.i x)) + ell (h (top.i x)) = ell x
  calc
    _ = ell (k y) + ell (x - k y) :=
      congrArg₂ (fun z w : R => z + w)
        ((congrArg (fun z : Jref => ell0 z) hy.symm).trans (hell0 y))
        (congrArg (fun z : A => ell z) hhi)
    _ = _ := by rw [← map_add, add_comm (k y) (x - k y), sub_add_cancel]

#print axioms extendsScalar_of_sameTargetProjectiveSlices21
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Slice
end
