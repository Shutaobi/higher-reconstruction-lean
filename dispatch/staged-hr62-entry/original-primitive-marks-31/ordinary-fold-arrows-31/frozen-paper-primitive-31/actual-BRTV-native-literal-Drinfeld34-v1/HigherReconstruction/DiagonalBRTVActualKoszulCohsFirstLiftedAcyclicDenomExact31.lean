import HigherReconstruction.DiagonalBRTVDrinfeld34RepresentedConeIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsAcyclicHZeroIso31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstLiftedStrictConeClass31
import HigherReconstruction.DiagonalBRTVActualKoszulCohsFirstConeDenominator31
import HigherReconstruction.DiagonalBRTVNativeConeTestUniqueClass31

/-! Compare the actual first native denominator with *any* represented
acyclic cone of the same lifted H⁰ class. The converse uses the true
strict representative of every class and invariance under cone Match. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
open DiagonalEnriched (Acyclic)
open TableHomLift31 (liftTable liftTableHZeroUp31 liftTableHZeroDown31)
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
  change V.inverseImage U = actualKoszulCohsHZeroQuasi31 F
  rw [actualKoszulCohsHZeroQuasi_eq_chosenAcyclicCone31]
  change V.inverseImage U = W.map J
  apply le_antisymm
  · intro A B f hf
    rcases A with ⟨A⟩
    rcases B with ⟨B⟩
    obtain ⟨g,hg⟩ := actualKoszulCohsHZero_strictClassSurj31 (A:=A) (B:=B) f
    change J.map g = f at hg
    obtain ⟨Z,hZ,hAZ⟩ := hf
    have hC : (liftTable L).ConeOverClass31 (X:=A) (Y:=B) (U.map f) (actualKoszulCohsProjectiveCone31 g) := by
      rw [← hg]
      exact actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31 g
    obtain ⟨m⟩ := Table.coneOverClass_match31 (U.map f) hC hZ
    let i := (liftTableHZeroDown31 L).mapIso (Table.originalHZeroMatchIso31 (liftTable L) m)
    have hgA : W g := actualKoszulCohs_acyclic_of_HZeroIso31 i hAZ
    exact hg ▸ W.map_mem_map J g hgA
  · apply (MorphismProperty.map_le_iff W (F:=J) (V.inverseImage U)).mpr
    intro A B g hg
    exact ⟨actualKoszulCohsProjectiveCone31 g,actualKoszulCohsFirstDrinfeldLiftConeOverStrictClass31 g,hg⟩

#print axioms actualKoszulCohsFirstRepresentedAcyclic_pullback31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
