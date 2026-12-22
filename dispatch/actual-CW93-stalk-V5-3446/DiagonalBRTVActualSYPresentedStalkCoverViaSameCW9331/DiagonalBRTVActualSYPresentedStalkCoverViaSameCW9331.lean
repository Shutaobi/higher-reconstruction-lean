import HigherReconstruction.DiagonalBRTVCWOmegaCor93PublishedFibreApplication31
import HigherReconstruction.DiagonalBRTVActualSYReferenceBoundedRealization31
import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaPresentedStalkCover31

/-! Move the precisely named Buchweitz/regular-ambient object statement
from the native *second* localization into the actual SY table using
the already checked CW93 `ιΘ` square on the same stalk object. The
external cover is about the ordinary localization, not about Σ. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory BoundedCoh BoundedQuotient PointRecovery.Morita
open FormalDiagonalHessian
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4500

def SecondDerivedPresentedStalkCover31 : Prop :=
  ∀ X : SecondDerived31 R,
    ∃ C : Coh R, ∃ _T : s.AmbientPresentationOfCoh31 C,
      Nonempty (X ≅ ((qAc R) ⋙ qPerf31 R).obj (StalkBounded.object C))

omit [Fintype I] in
theorem actualSYPresentedStalkCover_of_sameCW93_31
    (c : CW93PublishedFiniteChoice31 k R)
    (cover : SecondDerivedPresentedStalkCover31 k s) :
    ActualSYPresentedStalkCover31 k s := by
  intro X
  let Y : ActualSYHZeroObj31 k R := ⟨X⟩
  let D : SecondDerived31 R := c.reference.inverse.obj Y
  obtain ⟨C,T,⟨h⟩⟩ := cover D
  let p := (c.reference.counitIso.app Y).symm.trans (c.reference.functor.mapIso h)
  let q := p.trans (c.nativeComparison.app (StalkBounded.object C))
  exact ⟨C,T,⟨(actualSYHZeroToTable31 k).mapIso q⟩⟩

theorem actualSYPresentedStalkCover_of_publishedCW93_31 [IsLocalRing R]
    (hCW : CW93PublishedFiniteStatement31 k R)
    (cover : SecondDerivedPresentedStalkCover31 k s) :
    ActualSYPresentedStalkCover31 k s :=
  actualSYPresentedStalkCover_of_sameCW93_31 k s
    (nativeCW93PublishedChoice_on_fibre31 s hCW) cover

#print axioms SecondDerivedPresentedStalkCover31
#print axioms actualSYPresentedStalkCover_of_sameCW93_31
#print axioms actualSYPresentedStalkCover_of_publishedCW93_31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
