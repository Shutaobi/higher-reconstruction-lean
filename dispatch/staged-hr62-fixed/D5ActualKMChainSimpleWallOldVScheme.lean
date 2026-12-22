import D5ActualKMChainSimpleWallOldVConstantPoint
import HROriginalKMSecondPivotSpec

/-! The two actual affine maps lie over the same literal old V
point as Scheme morphisms over the simple-root wall. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
open OriginalRatioAmbient.HROriginalSecondPivotSpec
universe u
variable (K : Type u) [Field K]

theorem actualKMChainSimpleWallPivot_to_oldV (j : Fin 4) (right : Bool) :
    Spec.map (CommRingCat.ofHom (actualKMChainSimpleWallPivotRead K j right)) ≫
      pivotToV K (actualKMChainSimpleWallPivotIndex j right) =
    Spec.map (CommRingCat.ofHom (Polynomial.C : ActualKMChainSimpleWallBase K j →+*
      Polynomial (ActualKMChainSimpleWallBase K j))) ≫
      Spec.map (CommRingCat.ofHom (actualKMChainSimpleWallOldVPoint K j)) := by
  simp only [pivotToV, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg
    (fun f : OldVChart K →+* Polynomial (ActualKMChainSimpleWallBase K j) => Spec.map (CommRingCat.ofHom f))
    (actualKMChainSimpleWallOldVPoint_reads K j right).symm

#print axioms actualKMChainSimpleWallPivot_to_oldV
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
