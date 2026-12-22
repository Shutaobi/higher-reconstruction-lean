import HROriginalKMNamedA34NativeCompletedArrowComparison
import HROriginalKMPullbackTransportInv

/-! The two original named native affine opens meet inside the same
actual glued completed model. The two exact ordered fiber products
carry both of the original q₃/p₄ gluing arrows. -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativeCompletedActualOverlap

open OriginalRatioAmbient.HROriginalKMNamedA34SpecOpens
open HROriginalKMNamedA34CompletedChartPresentations HROriginalKMNamedA34CompletedWholeSpec
open HROriginalKMNamedA34NativePairComparison HROriginalKMNamedA34NativeCompletedArrowComparison
open HROriginalKMSixCompletedGlued HROriginalKMSixCompletedGlueTriple
open HROriginalKMPullbackTransportInv
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (c : K) (i : {z : K // z ^ 2 = -1}) (hV : A34OldVCompletedPushout c i)

local notation "a₃" => (some (2 : Fin 5))
local notation "a₄" => (some (3 : Fin 5))

def namedA34ThirdCompletedIncl : namedA34ThirdChart c i ⟶ originalSixCompletedGlued K c i.1 i.2 :=
  (namedA34ActualThirdWholeSpecIso c i hV).hom ≫ originalSixCompletedIncl K c i.1 i.2 a₃

def namedA34FourthCompletedIncl : namedA34FourthChart c i ⟶ originalSixCompletedGlued K c i.1 i.2 :=
  (namedA34ActualFourthWholeSpecIso c i hV).hom ≫ originalSixCompletedIncl K c i.1 i.2 a₄

theorem namedA34ThirdCompletedIncl_open : IsOpenImmersion (namedA34ThirdCompletedIncl c i hV) := by
  let e := namedA34ActualThirdWholeSpecIso c i hV
  letI : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  letI := originalSixCompletedIncl_open K c i.1 i.2 a₃
  change IsOpenImmersion (e.hom ≫ originalSixCompletedIncl K c i.1 i.2 a₃)
  infer_instance

theorem namedA34FourthCompletedIncl_open : IsOpenImmersion (namedA34FourthCompletedIncl c i hV) := by
  let e := namedA34ActualFourthWholeSpecIso c i hV
  letI : IsIso e.hom := ⟨⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩
  letI := originalSixCompletedIncl_open K c i.1 i.2 a₄
  change IsOpenImmersion (e.hom ≫ originalSixCompletedIncl K c i.1 i.2 a₄)
  infer_instance

theorem namedA34CompletedActualOverlap34_isPullback :
    IsPullback (namedA34ThirdLeg c i) ((namedA34OverlapIso c i).inv ≫ namedA34FourthLeg c i)
      (namedA34ThirdCompletedIncl c i hV) (namedA34FourthCompletedIncl c i hV) := by
  refine pullback_transport_from_inverse (originalSixCompletedPairPullbackInGlued K c i.1 i.2 a₃ a₄)
    (namedA34ActualPair34Iso c i hV) (namedA34ActualThirdWholeSpecIso c i hV)
    (namedA34ActualFourthWholeSpecIso c i hV) (Iso.refl _)
    (namedA34ActualPair34_first c i hV) ?_ ?_ ?_
  · rw [← Category.assoc, namedA34ActualPair_swap34, Category.assoc,
      namedA34ActualPair43_first, ← Category.assoc]
  · simp only [Iso.refl_hom, Category.comp_id, namedA34ThirdCompletedIncl]
  · simp only [Iso.refl_hom, Category.comp_id, namedA34FourthCompletedIncl]

theorem namedA34CompletedActualOverlap43_isPullback :
    IsPullback (namedA34FourthLeg c i) ((namedA34OverlapIso c i).hom ≫ namedA34ThirdLeg c i)
      (namedA34FourthCompletedIncl c i hV) (namedA34ThirdCompletedIncl c i hV) := by
  refine pullback_transport_from_inverse (originalSixCompletedPairPullbackInGlued K c i.1 i.2 a₄ a₃)
    (namedA34ActualPair43Iso c i hV) (namedA34ActualFourthWholeSpecIso c i hV)
    (namedA34ActualThirdWholeSpecIso c i hV) (Iso.refl _)
    (namedA34ActualPair43_first c i hV) ?_ ?_ ?_
  · rw [← Category.assoc, namedA34ActualPair_swap43, Category.assoc,
      namedA34ActualPair34_first, ← Category.assoc]
  · simp only [Iso.refl_hom, Category.comp_id, namedA34FourthCompletedIncl]
  · simp only [Iso.refl_hom, Category.comp_id, namedA34ThirdCompletedIncl]

#print axioms namedA34ThirdCompletedIncl_open
#print axioms namedA34FourthCompletedIncl_open
#print axioms namedA34CompletedActualOverlap34_isPullback
#print axioms namedA34CompletedActualOverlap43_isPullback

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedA34NativeCompletedActualOverlap
