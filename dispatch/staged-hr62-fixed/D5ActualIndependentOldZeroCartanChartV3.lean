import D5ActualIndependentOldWireSixCover
import D5ActualOriginalWireZeroCartanPushout
import Mathlib.Algebra.Category.Ring.Constructions

/-! On each exact old independent affine chart, the zero-Cartan
fiber is the literal tensor over the old Wire. Both morphisms are
the actual tensor inclusions over the given old chart scalar. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMSixChartSurfaceRingDiagram HROriginalKMIndependentOldRawAtlas HROriginalKMNativeSpecPushout
open scoped TensorProduct
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance wireZeroCartanAlgebra : Algebra (HROriginalWireBase.Surface K) (OriginalWireZeroCartanRing K) :=
  (originalWireZeroCartanQuotient K).toAlgebra

local instance wireZeroCartanScalarComm :
    SMulCommClass (HROriginalWireBase.Surface K) (HROriginalWireBase.Surface K)
      (OriginalWireZeroCartanRing K) :=
  ⟨fun a b x =>
    show originalWireZeroCartanQuotient K a * (originalWireZeroCartanQuotient K b * x) =
      originalWireZeroCartanQuotient K b * (originalWireZeroCartanQuotient K a * x) from by
      ac_rfl⟩

local instance independentOldChartWireAlgebra (a : Option (Fin 5)) :
    Algebra (HROriginalWireBase.Surface K) (originalSixChartRing K a) :=
  (originalSixChartScalar K a).hom.toAlgebra

abbrev IndependentOldZeroCartanChartRing (a : Option (Fin 5)) :=
  OriginalWireZeroCartanRing K ⊗[HROriginalWireBase.Surface K] (originalSixChartRing K a)

def independentOldZeroCartanChartToOld (a : Option (Fin 5)) :
    Spec (CommRingCat.of (IndependentOldZeroCartanChartRing K a)) ⟶ Spec (originalSixChartRing K a) :=
  Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
    originalSixChartRing K a →ₐ[HROriginalWireBase.Surface K] IndependentOldZeroCartanChartRing K a).toRingHom))

def independentOldZeroCartanChartToBase (a : Option (Fin 5)) :
    Spec (CommRingCat.of (IndependentOldZeroCartanChartRing K a)) ⟶ Spec (CommRingCat.of (OriginalWireZeroCartanRing K)) :=
  Spec.map (CommRingCat.ofHom ((Algebra.TensorProduct.includeLeft :
    OriginalWireZeroCartanRing K →ₐ[HROriginalWireBase.Surface K] IndependentOldZeroCartanChartRing K a).toRingHom))

theorem independentOldZeroCartanChart_isPullback (a : Option (Fin 5)) :
    IsPullback (independentOldZeroCartanChartToOld K a) (independentOldZeroCartanChartToBase K a)
      (independentOldWireSixIncl K a ≫ independentOldRawWireProjection K)
      (Spec.map (CommRingCat.ofHom (originalWireZeroCartanQuotient K))) := by
  rw [independentOldWireSixIncl_reads]
  exact nativeSpec_of_ring_pushout (CommRingCat.isPushout_tensorProduct
    (HROriginalWireBase.Surface K) (OriginalWireZeroCartanRing K) (originalSixChartRing K a))

#print axioms independentOldZeroCartanChart_isPullback
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
