import HROriginalKMRelativeOpenCoverRanges

/-! The local square of a covered original geometry is the actual
global inverse-image open, proven by its precise underlying range
and the two original arrows. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverCartesian

open HROriginalKMRelativeOpenCoverRanges
universe u v
variable {P X Y Z : Scheme.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} (l : P ⟶ X) (r : P ⟶ Y)
variable [IsOpenImmersion l] [IsOpenImmersion g]
variable (w : l ≫ f = r ≫ g)
variable (hr : Set.range l.base = f.base ⁻¹' Set.range g.base)

include w hr in
theorem openCartesian_of_range : IsPullback l r f g := by
  let n := IsOpenImmersion.isoOfRangeEq l (pullback.fst f g) (by
    rw [IsOpenImmersion.range_pullback_fst_of_right]
    exact hr)
  have hf : n.hom ≫ pullback.fst f g = l := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have hs : n.hom ≫ pullback.snd f g = r := by
    rw [← cancel_mono g, Category.assoc, ← pullback.condition, ← Category.assoc, hf]
    exact w
  refine (IsPullback.of_hasPullback f g).of_iso n.symm (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp [← hf]
  · simp [← hs]
  · simp
  · simp

variable {I : Type v} {X₀ Y₀ : Scheme.{u}} (A : Data I X₀ Y₀)

theorem inverseCoverCartesian (i : I) :
    IsPullback (A.newIncl i) (A.localMap i) A.globalMap (A.oldIncl i) := by
  letI := A.oldIncl_open i
  letI := A.newIncl_open i
  exact openCartesian_of_range (A.newIncl i) (A.localMap i) (A.mapCommutes i) (A.inverseRange i)

#print axioms openCartesian_of_range
#print axioms inverseCoverCartesian

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMRelativeOpenCoverCartesian
