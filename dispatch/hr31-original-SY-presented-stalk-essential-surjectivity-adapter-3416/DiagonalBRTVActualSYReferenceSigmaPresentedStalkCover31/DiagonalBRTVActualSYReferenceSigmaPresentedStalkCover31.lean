import HigherReconstruction.DiagonalBRTVActualSYReferenceSigmaStalkOfAmbientPresentation31

/-! Exact essential-surjectivity trust cut for the actual Σ. The only
object-level external input not handled here is the same native SY
object represented by an actual coherent stalk with a length-one
ambient projective presentation. The equivalence is not inferred
without full/faithful on this same functor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxHeartbeats 850000
set_option maxRecDepth 4500

def ActualSYPresentedStalkCover31 : Prop :=
  ∀ X : (actualSYReferenceSingularity31 k (R:=R)).model.Obj,
    ∃ C : Coh R, ∃ _T : s.AmbientPresentationOfCoh31 C,
      Nonempty ((⟨X⟩ :
        Table.OriginalHZeroObj31 (actualSYReferenceSingularity31 k (R:=R)).model.dg) ≅
        ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule C⟩)

theorem actualSYReferenceSigmaEssSurjOfPresentedStalks31
    (h : ActualSYPresentedStalkCover31 k s) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).EssSurj := by
  refine ⟨?_⟩
  rintro ⟨X⟩
  obtain ⟨C,T,⟨e⟩⟩ := h X
  obtain ⟨Q,⟨b⟩⟩ := actualSYReferenceSigmaStalkOfAmbientPresentation31 k s a C T
  exact ⟨Q,⟨b.trans e.symm⟩⟩

theorem actualSYReferenceSigmaIsEquivalenceOfPresentedStalks31
    (h : ActualSYPresentedStalkCover31 k s)
    (hfull : (actualSYReferenceLiteralCokerFunctor31 k s a).Full)
    (hfaith : (actualSYReferenceLiteralCokerFunctor31 k s a).Faithful) :
    (actualSYReferenceLiteralCokerFunctor31 k s a).IsEquivalence :=
  { full := hfull
    faithful := hfaith
    essSurj := actualSYReferenceSigmaEssSurjOfPresentedStalks31 k s a h }

#print axioms ActualSYPresentedStalkCover31
#print axioms actualSYReferenceSigmaEssSurjOfPresentedStalks31
#print axioms actualSYReferenceSigmaIsEquivalenceOfPresentedStalks31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
