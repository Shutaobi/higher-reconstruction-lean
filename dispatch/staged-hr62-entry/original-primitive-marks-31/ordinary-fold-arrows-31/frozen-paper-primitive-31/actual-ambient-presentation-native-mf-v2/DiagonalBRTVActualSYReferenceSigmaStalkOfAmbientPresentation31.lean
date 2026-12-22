import HigherReconstruction.DiagonalBRTVActualEntryCokOfAmbientPresentation31
import HigherReconstruction.DiagonalBRTVActualSYReferenceLiteralCokerFunctor31

/-! The actual Σ unit is essentially surjective *on coherent stalks
with a supplied ambient length-one projective presentation*. This does
not assert an arbitrary bounded singular Yoneda object has one. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
universe u
variable (k : Type u) [Field k] {I R : Type u} [Fintype I] [CommRing R] [Algebra k R]
variable {F : P k I} (s : Fibre k R F) (a : Affine F)
set_option maxHeartbeats 850000
set_option maxRecDepth 4400

theorem actualSYReferenceSigmaStalkOfAmbientPresentation31
    (C : Coh R) (T : s.AmbientPresentationOfCoh31 C) :
    ∃ Q, Nonempty ((actualSYReferenceLiteralCokerFunctor31 k s a).obj Q ≅
      ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule C⟩) := by
  obtain ⟨Q,⟨e⟩⟩ := s.actualEntryCokOfAmbientPresentation31 C T
  let L := (actualSYReferenceSingularity31 k (R:=R)).model.dg
  let X := s.entryCok Q.down
  let p : (⟨X⟩ : OriginalCohCat31 R) ≅ ⟨C⟩ := {
    hom := e.toLinearMap
    inv := e.symm.toLinearMap
    hom_inv_id := LinearMap.ext e.symm_apply_apply
    inv_hom_id := LinearMap.ext e.apply_symm_apply }
  let D : OriginalTableHZero31 (actualSYReferenceSingularity31 k (R:=R)).model :=
    ⟨(actualSYReferenceSingularity31 k (R:=R)).coh.atModule C⟩
  let m : L.Match ((actualSYReferenceSingularity31 k (R:=R)).coh.atModule X) D.obj :=
    ((actualSYReferenceSingularity31 k (R:=R)).coh.matching e).some
  exact ⟨⟨Q⟩, ⟨Table.originalHZeroMatchIso31 L m⟩⟩

#print axioms actualSYReferenceSigmaStalkOfAmbientPresentation31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
