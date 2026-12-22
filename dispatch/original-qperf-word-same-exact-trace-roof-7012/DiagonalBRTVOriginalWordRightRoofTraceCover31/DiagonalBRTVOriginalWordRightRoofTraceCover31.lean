import HigherReconstruction.DiagonalBRTVNativeWordClosedTraceRoof31
import HigherReconstruction.DiagonalBRTVOriginalWordRoofPostClearSameRawRead31

/-! Read the actual traced closed-word output as a roof for the same
original Word H⁰ arrow: keep its target, denominator, numerator and
degree-minus-one boundary. No equivalence with the native second
quotient is claimed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R
local notation "Q" => qAc R ⋙ qPerf31 R
local notation "F" => wordImageAfterPerf31 k

theorem actualWordHZero_rightRoofTraceCover31 {A B : BoundedCoh R}
    (x : (F).obj ((Q).obj A) ⟶ (F).obj ((Q).obj B)) :
    ∃ (Z : BoundedCoh R) (s : B ⟶ Z) (a : A ⟶ Z), NativePerfectConeTrace31 R s ∧
      x ≫ (F).map ((Q).map s) = (F).map ((Q).map a) := by
  change WordHZero31 k K A B at x
  obtain ⟨z,rfl⟩ := (wordBoundaries0_31 k K A B).mkQ_surjective x
  obtain ⟨Z,s,hs,a,u,hu⟩ := nativeClosedWord_has_zero_trace_repr31 k A B z.val
    (LinearMap.mem_ker.mp z.property)
  refine ⟨Z,s,a,hs,?_⟩
  exact actualWordHZero_postClearSameRawRead31 k z s a u hu

#print axioms actualWordHZero_rightRoofTraceCover31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
