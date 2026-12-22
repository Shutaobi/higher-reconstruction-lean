import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstAcyclicImageDatum31

/-! The represented-acyclic denominator on the literal Hom lift has
exactly the original projective quasi-isomorphism image underneath it.
Use the verified map-surjection as a whole function. -/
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
  let J := actualKoszulCohsStrictToHZero31 F
  let W := actualKoszulCohsChosenAcyclicConeProperty31 F
  have hObj : Function.Surjective J.obj := by
    rintro ⟨A⟩
    exact ⟨A,rfl⟩
  have hMap : ∀ A B : actualKoszulFiniteProjectiveObj31 F, Function.Surjective
      (J.map : (A ⟶ B) → (J.obj A ⟶ J.obj B)) :=
    actualKoszulCohsAcyclicIso_mapSurj31 (F:=F)
  have hCore := (actualKoszulCohsFirstAcyclicImageDatum31 F).representedPullback_eq_image31 J W
    (actualKoszulCohsFirstAcyclicImageDatum_projection31 F)
    (actualKoszulCohsFirstAcyclicImageDatum_property31 F) hObj hMap
  exact hCore.trans (actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31 F).symm

#print axioms actualKoszulCohsFirstRepresentedAcyclic_pullback31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
