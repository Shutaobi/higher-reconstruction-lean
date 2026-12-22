import HigherReconstruction.DiagonalBRTVMorphismPropertyMapInverseImageOnto31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicStrictPreimage31

/-! Push forward the exact strict preimage along the original projection.
This retains the arrow-iso closure in MorphismProperty.map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftTableHZeroUp31)
universe u
variable {k I : Type u} [Field k]

theorem actualKoszulCohsFirstRepresentedAcyclic_pullback31 (F : P k I) :
    (Table.drinfeld34RepresentedConeFamily31 (liftTable (actualKoszulFiniteProjectiveCohsTable31 F))
      (fun A => Acyclic A.val.base.cochain)).inverseImage
      (liftTableHZeroUp31 (actualKoszulFiniteProjectiveCohsTable31 F)) = actualKoszulCohsHZeroQuasi31 F := by
  let L := actualKoszulFiniteProjectiveCohsTable31 F
  let U := liftTableHZeroUp31 L
  let V := Table.drinfeld34RepresentedConeFamily31 (liftTable L) (fun A => Acyclic A.val.base.cochain)
  let W := actualKoszulCohsChosenAcyclicConeProperty31 F
  let J := actualKoszulCohsStrictToHZero31 F
  letI : V.RespectsIso := Table.drinfeld34RepresentedCone_respectsIso31 _ _
  letI : (V.inverseImage U).RespectsIso := MorphismProperty.RespectsIso.inverseImage V U
  have hObj : Function.Surjective J.obj := by
    rintro ⟨A⟩
    exact ⟨A,rfl⟩
  have hMap : ∀ A B : actualKoszulFiniteProjectiveObj31 F, Function.Surjective
      (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B)) :=
    actualKoszulCohsAcyclicIso_mapSurj31 (F:=F)
  have hs : (V.inverseImage U).inverseImage J = W :=
    actualKoszulCohsFirstRepresentedAcyclic_strictPreimage31 F
  change (V.inverseImage U) = actualKoszulCohsHZeroQuasi31 F
  calc
    V.inverseImage U = ((V.inverseImage U).inverseImage J).map J :=
      (originalMorphismProperty_map_inverseImage_of_onto31 J (V.inverseImage U) hObj hMap).symm
    _ = W.map J := congrArg (fun T : MorphismProperty (actualKoszulFiniteProjectiveObj31 F) => T.map J) hs
    _ = actualKoszulCohsHZeroQuasi31 F := (actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31 F).symm

#print axioms actualKoszulCohsFirstRepresentedAcyclic_pullback31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
