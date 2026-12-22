import HigherReconstruction.DiagonalBRTVOriginalWordRoofPostClearClassRead31

/-! Read the already specified native raw denominator and numerator through the actual Word functor. No new roof or equivalence is constructed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
open CategoryTheory BoundedCoh
open DiagonalTower.NativeRightRoof
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
local notation "K" => nativePerfectK31 R
local notation "Q" => qAc R ⋙ qPerf31 R
local notation "F" => wordImageAfterPerf31 k

theorem actualWordHZero_postClearSameRawRead31 {A B C : BoundedCoh R}
    (z : ↥(LinearMap.ker (wordD31 k K (A:=A) (B:=B) 0)))
    (s : B ⟶ C) (f : A ⟶ C) (u : Word k K A C (-1))
    (he : nativeZeroPostWord31 k K (ofChain (A:=B) (B:=C) s).val 0 z.val =
      zeroWord k K (ofChain (A:=A) (B:=C) f).val + wordBoundaryRaw0_31 k K A C u) :
    (show (F).obj ((Q).obj A) ⟶ (F).obj ((Q).obj B) from wordHZeroClass31 k K A B z) ≫
      (F).map ((Q).map s) = (F).map ((Q).map f) := by
  have hsread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map s) =
      (wordHZeroChainFunctor31 k K).map s := wordImageAfterPerf_map_native31 k s
  have hfread : (wordImageAfterPerf31 k).map ((qAc R ⋙ qPerf31 R).map f) =
      (wordHZeroChainFunctor31 k K).map f := wordImageAfterPerf_map_native31 k f
  rw [hsread, hfread]
  exact actualWordHZero_postClearClassRead31 k z s f u he

#print axioms actualWordHZero_postClearSameRawRead31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedQuotient
end
