import D5ActualIndependentOldWireResidueFibre
import HROriginalKMIndependentOldRawIsoOverWire

/-! At each actual point of the original Wire, the previously proved
independent old residue fibre itself is Cartesian for the literal
six-chart projection. Only its leg to the source is composed with
the existing inverse over Wire. No new fibre model is introduced. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMOriginalCartanBase HROriginalKMIndependentOldRawAtlas
open HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (x : PrimeSpectrum (HROriginalWireBase.Surface K))

theorem originalSixWireResidueFibre_isPullback :
    IsPullback
      (independentOldWireFieldFibre_toOld K (originalOldWireResidueRead x) ≫
        (nativeToIndependentOldRawIso K).inv)
      (independentOldWireFieldFibre_toField K (originalOldWireResidueRead x))
      (originalSixWireProjection K) (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x))) := by
  let e := nativeToIndependentOldRawIso K
  have rew : e.hom ≫ independentOldRawWireProjection K = originalSixWireProjection K :=
    nativeToIndependentOldRawIso_over_wire K
  have right : IsPullback (independentOldRawWireProjection K) e.inv (𝟙 _) (originalSixWireProjection K) :=
    IsPullback.of_vert_isIso ⟨by
      calc
        _ = independentOldRawWireProjection K := Category.comp_id _
        _ = e.inv ≫ (e.hom ≫ independentOldRawWireProjection K) :=
          (Iso.inv_hom_id_assoc e _).symm
        _ = _ := congrArg (fun f => e.inv ≫ f) rew⟩
  have pasted := (independentOldWireResidueFibre_isPullback K x).paste_horiz right.flip
  simpa only [Category.comp_id] using pasted

#print axioms originalSixWireResidueFibre_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
