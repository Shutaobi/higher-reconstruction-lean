import HROriginalKMNamedSixMixedPairGeneration
import HROriginalKMNamedSixPivotPairGeneration
import HROriginalKMTensorUniversalTools

/-! Over the single original contraction Surface the actual 36 named
chart tensor/pushout maps onto the actual atlas intersection ring.
This is the algebraic closed-diagonal input for native glue. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixPairSeparation

open CategoryTheory CategoryTheory.Limits
open HROriginalWireBase HROriginalKMSixChartSurfaceRingDiagram HROriginalKMTensorUniversalTools
open HROriginalPrincipalPairGeneration HROriginalKMNamedSixMixedGeneration HROriginalKMNamedSixPivotGeneration
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalSixPairProducts (a b : Option (Fin 5)) :
    PairProducts (originalSixPairFstRing K a b).hom (originalSixPairSndRing K a b).hom := by
  cases a with
  | none =>
    cases b with
    | none =>
      intro z
      exact ⟨z, 1, mul_one z⟩
    | some j => exact originalSixMixedPairProducts K j
  | some i =>
    cases b with
    | none => exact originalSixMixedPairProducts_reverse K i
    | some j => exact originalSixPivotPairProducts K i j

local instance originalNamedSixChartAlgebra (a : Option (Fin 5)) :
    Algebra (HROriginalWireBase.Surface K) (originalSixChartRing K a) :=
  (originalSixChartScalar K a).hom.toAlgebra

def originalSixPairProduct (a b : Option (Fin 5)) : CommRingCat.{u} :=
  .of ((originalSixChartRing K a) ⊗[HROriginalWireBase.Surface K] (originalSixChartRing K b))

def originalSixPairProductLeft (a b : Option (Fin 5)) :
    originalSixChartRing K a ⟶ originalSixPairProduct K a b :=
  CommRingCat.ofHom (tensorLeftRing (HROriginalWireBase.Surface K) (originalSixChartRing K a) (originalSixChartRing K b))

def originalSixPairProductRight (a b : Option (Fin 5)) :
    originalSixChartRing K b ⟶ originalSixPairProduct K a b :=
  CommRingCat.ofHom (tensorRightRing (HROriginalWireBase.Surface K) (originalSixChartRing K a) (originalSixChartRing K b))

omit [CharZero K] in
theorem originalSixPairProduct_isPushout (a b : Option (Fin 5)) :
    IsPushout (originalSixChartScalar K a) (originalSixChartScalar K b)
      (originalSixPairProductLeft K a b) (originalSixPairProductRight K a b) :=
  tensorRing_pushout (HROriginalWireBase.Surface K) (originalSixChartRing K a) (originalSixChartRing K b)

def originalSixPairProductToOverlap (a b : Option (Fin 5)) :
    originalSixPairProduct K a b ⟶ originalSixPairRing K a b :=
  (originalSixPairProduct_isPushout K a b).desc (originalSixPairFstRing K a b)
    (originalSixPairSndRing K a b) (originalSixPairRing_same_surface K a b)

theorem originalSixPairProductToOverlap_left (a b : Option (Fin 5)) :
    originalSixPairProductLeft K a b ≫ originalSixPairProductToOverlap K a b = originalSixPairFstRing K a b :=
  (originalSixPairProduct_isPushout K a b).inl_desc (originalSixPairFstRing K a b)
    (originalSixPairSndRing K a b) (originalSixPairRing_same_surface K a b)

theorem originalSixPairProductToOverlap_right (a b : Option (Fin 5)) :
    originalSixPairProductRight K a b ≫ originalSixPairProductToOverlap K a b = originalSixPairSndRing K a b :=
  (originalSixPairProduct_isPushout K a b).inr_desc (originalSixPairFstRing K a b)
    (originalSixPairSndRing K a b) (originalSixPairRing_same_surface K a b)

theorem originalSixPairProductToOverlap_surjective (a b : Option (Fin 5)) :
    Function.Surjective (originalSixPairProductToOverlap K a b).hom :=
  pairProducts_map_surjective (originalSixPairFstRing K a b).hom (originalSixPairSndRing K a b).hom
    (originalSixPairProducts K a b) (originalSixPairProductToOverlap K a b).hom
    (originalSixPairProductLeft K a b).hom (originalSixPairProductRight K a b).hom
    (congrArg (fun q : originalSixChartRing K a ⟶ originalSixPairRing K a b => q.hom)
      (originalSixPairProductToOverlap_left K a b))
    (congrArg (fun q : originalSixChartRing K b ⟶ originalSixPairRing K a b => q.hom)
      (originalSixPairProductToOverlap_right K a b))

#print axioms originalSixPairProducts
#print axioms originalSixPairProduct_isPushout
#print axioms originalSixPairProductToOverlap_left
#print axioms originalSixPairProductToOverlap_right
#print axioms originalSixPairProductToOverlap_surjective

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMNamedSixPairSeparation
