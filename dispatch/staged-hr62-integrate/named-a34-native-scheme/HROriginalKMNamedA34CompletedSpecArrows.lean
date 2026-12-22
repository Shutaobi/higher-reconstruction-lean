import HROriginalKMNamedA34CompletedRingArrows
import HROriginalKMNamedA34SpecOpens
import HROriginalKMSixCompletedGlued

/-! The marked native adjacent charts and their two oriented
overlap charts are identified with the actual affine pieces of the
glued completed scheme. Naturality is for the actual gluing maps. -/

open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedSpecArrows

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34CompletedRingIso
open HROriginalKMNamedA34CompletedRingArrows HROriginalKMSixCompletedGlueTriple
open HROriginalKMPrincipalRingScheme
universe u

private def contravariantSpecIso {R S : CommRingCat.{u}} (e : R ≅ S) : Spec S ≅ Spec R where
  hom := Spec.map e.hom
  inv := Spec.map e.inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

def namedA34ThirdCompletedSpecIso : namedA34ThirdChart c i ≅ completedSixChart K c i.1 i.2 a₃ :=
  contravariantSpecIso (namedA34ThirdCompletedRingIso c i hV)

def namedA34FourthCompletedSpecIso : namedA34FourthChart c i ≅ completedSixChart K c i.1 i.2 a₄ :=
  contravariantSpecIso (namedA34FourthCompletedRingIso c i hV)

def namedA34ThirdPairCompletedSpecIso : namedA34ThirdOverlap c i ≅ completedSixPair K c i.1 i.2 a₃ a₄ :=
  contravariantSpecIso (namedA34ThirdPairCompletedRingIso c i hV)

def namedA34FourthPairCompletedSpecIso : namedA34FourthOverlap c i ≅ completedSixPair K c i.1 i.2 a₄ a₃ :=
  contravariantSpecIso (namedA34FourthPairCompletedRingIso c i hV)

theorem namedA34ThirdCompletedSpecIso_leg :
    (namedA34ThirdPairCompletedSpecIso c i hV).hom ≫ completedSixF K c i.1 i.2 a₃ a₄ =
      namedA34ThirdLeg c i ≫ (namedA34ThirdCompletedSpecIso c i hV).hom := by
  simp only [namedA34ThirdPairCompletedSpecIso, namedA34ThirdCompletedSpecIso, contravariantSpecIso,
    completedSixF, namedA34ThirdLeg, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) (namedA34ThirdCompletedRingIso_leg c i hV).symm

theorem namedA34FourthCompletedSpecIso_leg :
    (namedA34FourthPairCompletedSpecIso c i hV).hom ≫ completedSixF K c i.1 i.2 a₄ a₃ =
      namedA34FourthLeg c i ≫ (namedA34FourthCompletedSpecIso c i hV).hom := by
  simp only [namedA34FourthPairCompletedSpecIso, namedA34FourthCompletedSpecIso, contravariantSpecIso,
    completedSixF, namedA34FourthLeg, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) (namedA34FourthCompletedRingIso_leg c i hV).symm

theorem namedA34CompletedSpecIso_swap34 :
    (namedA34ThirdPairCompletedSpecIso c i hV).hom ≫ completedSixT K c i.1 i.2 a₃ a₄ =
      (namedA34OverlapIso c i).inv ≫ (namedA34FourthPairCompletedSpecIso c i hV).hom := by
  simp only [namedA34ThirdPairCompletedSpecIso, namedA34FourthPairCompletedSpecIso, contravariantSpecIso,
    completedSixT, namedA34OverlapIso_inv, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) (namedA34CompletedRingIso_swap34 c i hV).symm

theorem namedA34CompletedSpecIso_swap43 :
    (namedA34FourthPairCompletedSpecIso c i hV).hom ≫ completedSixT K c i.1 i.2 a₄ a₃ =
      (namedA34OverlapIso c i).hom ≫ (namedA34ThirdPairCompletedSpecIso c i hV).hom := by
  simp only [namedA34ThirdPairCompletedSpecIso, namedA34FourthPairCompletedSpecIso, contravariantSpecIso,
    completedSixT, namedA34OverlapIso_hom, exactSpecMap, ← Spec.map_comp]
  exact congrArg (fun m => Spec.map m) (namedA34CompletedRingIso_swap43 c i hV).symm

#print axioms namedA34ThirdCompletedSpecIso_leg
#print axioms namedA34FourthCompletedSpecIso_leg
#print axioms namedA34CompletedSpecIso_swap34
#print axioms namedA34CompletedSpecIso_swap43

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34CompletedSpecArrows
