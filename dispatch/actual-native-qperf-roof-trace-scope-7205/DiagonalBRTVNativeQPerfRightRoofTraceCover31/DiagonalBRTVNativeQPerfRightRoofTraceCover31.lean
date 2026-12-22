import HigherReconstruction.DiagonalBRTVOriginalWordRightRoofTraceCover31
import HigherReconstruction.DiagonalBRTVActualWordHZeroEquivalence31

/-! Lift the actual traced Word roof back to the same native second
quotient. Only the exact already proved faithfulness of
wordImageAfterPerf31 is used: the raw numerator, denominator, trace and
terminal object in the Word roof are not chosen again. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]

local notation "Q" => qAc R ⋙ qPerf31 R
local notation "F" => wordImageAfterPerf31 (R:=R) k

include k in
theorem actualNativeQPerf_rightRoofTraceCover31 {A B : BoundedCoh R}
    (x : (Q).obj A ⟶ (Q).obj B) :
    ∃ (Z : BoundedCoh R) (s : B ⟶ Z) (a : A ⟶ Z), NativePerfectConeTrace31 R s ∧
      x ≫ (Q).map s = (Q).map a := by
  obtain ⟨Z,s,a,hs,hRead⟩ :=
    actualWordHZero_rightRoofTraceCover31 k (A:=A) (B:=B) ((F).map x)
  refine ⟨Z,s,a,hs,?_⟩
  apply actualWordHZero_qPerf_faithful_on31 (R:=R) k (A:=A) (B:=Z)
  simpa only [CategoryTheory.Functor.map_comp] using hRead

#print axioms actualNativeQPerf_rightRoofTraceCover31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
