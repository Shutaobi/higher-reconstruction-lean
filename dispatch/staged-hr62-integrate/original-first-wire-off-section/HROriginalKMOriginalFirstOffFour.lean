import HROriginalKMOriginalFirstWireOffUGlobal
import HROriginalKMOriginalFirstWireOffVGlobal

/-! The four actual wire principal opens, indexed in their original
A, B, C, D order, with the maps already proved at the corresponding
literal chart. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstOffFour
open HROriginalWireBase HROriginalFirstVWireSide HROriginalFirstWire
open HROriginalFirstWireOffUGlobal HROriginalFirstWireOffVGlobal HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

def offFirstDen : Fin 4 → HROriginalWireBase.Surface K :=
  ![(originalVWireSide K).a, (originalVWireSide K).b, (originalVWireSide K).c, (originalVWireSide K).e]

abbrev offFirstChart (j : Fin 4) : Scheme.{u} :=
  Spec (CommRingCat.of (Localization.Away (offFirstDen K j)))

def offFirstIncl (j : Fin 4) : offFirstChart K j ⟶ Spec (CommRingCat.of (HROriginalWireBase.Surface K)) :=
  exactPrincipalSpec (offFirstDen K j)

theorem offFirstIncl_open (j : Fin 4) : IsOpenImmersion (offFirstIncl K j) :=
  exactPrincipalSpec_open (offFirstDen K j)

def offFirstLift (j : Fin 4) : offFirstChart K j ⟶ firstWire K := by
  fin_cases j
  · exact originalFirstWireOnA K
  · exact originalFirstWireOnB K
  · exact originalFirstWireOnC K
  · exact originalFirstWireOnD K

theorem offFirstChart_isPullback (j : Fin 4) :
    IsPullback (offFirstLift K j) (𝟙 _) (toOriginalHypersurface K) (offFirstIncl K j) := by
  fin_cases j
  · exact originalFirstWire_over_A_isPullback K
  · exact originalFirstWire_over_B_isPullback K
  · exact originalFirstWire_over_C_isPullback K
  · exact originalFirstWire_over_D_isPullback K

#print axioms offFirstIncl_open
#print axioms offFirstChart_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstOffFour
