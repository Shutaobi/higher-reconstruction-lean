import HigherReconstruction.DiagonalBRTVNativeConePredecessorInputInv31
import HigherReconstruction.DiagonalBRTVNativeChainConePredecessorNullFill31

/-! On Cone(f)[−1] the literal predecessor followed by f is null by
minus the transported first projection. No acyclicity is needed here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory DiagonalTower
open NativeHomotopy (NativeHomotopic)
universe u
variable {R : Type u} [CommRing R]

def actualNativeConePredNegativeFirst31 {A B : BoundedCoh R} (f : A ⟶ B) (i : ℤ) :
    (nativeShift31 (chainCone31 f) (-1)).cochain.X (i+1) →ₗ[R] B.cochain.X i :=
  -((LinearMap.fst R (B.cochain.X i) (A.cochain.X (i+1))).comp
    (actualNativeConePredShiftInputInv31 (chainCone31 f) i))

theorem actualNativeConePredNegativeFirst_read31 {A B : BoundedCoh R} (f : A ⟶ B) (i : ℤ)
    (z : (chainCone31 f).cochain.X i) :
    actualNativeConePredNegativeFirst31 f i (actualNativeConePredShiftInput31 (chainCone31 f) i z) =
      -(show B.cochain.X i × A.cochain.X (i+1) from z).1 := by
  change -(show B.cochain.X i × A.cochain.X (i+1) from
    actualNativeConePredShiftInputInv31 (chainCone31 f) i
      (actualNativeConePredShiftInput31 (chainCone31 f) i z)).1 = _
  rw [actualNativeConePredShiftInput_inv_apply31]

theorem actualNativeConePred_comp_nativeNull31 {A B : BoundedCoh R} (f : A ⟶ B) :
    NativeHomotopic (A:=nativeShift31 (chainCone31 f) (-1)) (B:=B)
      (actualNativeChainConePredecessorProjection31 f ≫ f)
      (actualNativeConePredZeroChain31 (nativeShift31 (chainCone31 f) (-1)) B) := by
  let D := chainCone31 f
  let P : Chain (nativeShift31 D (-1)).cochain A.cochain :=
    actualNativeChainConePredecessorProjection31 f
  let F : Chain A.cochain B.cochain := f
  refine ⟨actualNativeConePredNegativeFirst31 f, ?_⟩
  intro i x
  let z : B.cochain.X i × A.cochain.X (i+1) := actualNativeConePredShiftInputInv31 D i x
  have hz : actualNativeConePredShiftInput31 D i (z.1,z.2) = x :=
    actualNativeConePredShiftInput_apply_inv31 D i x
  rw [← hz]
  change F.app (i+1) (P.app (i+1) (actualNativeConePredShiftInput31 D i (z.1,z.2))) - 0 =
    B.cochain.d i (actualNativeConePredNegativeFirst31 f i
      (actualNativeConePredShiftInput31 D i (z.1,z.2))) +
      actualNativeConePredNegativeFirst31 f (i+1) ((nativeShift31 D (-1)).cochain.d (i+1)
        (actualNativeConePredShiftInput31 D i (z.1,z.2)))
  have hd : actualNativeConePredNegativeFirst31 f (i+1)
      (actualNativeConePredShiftInput31 D (i+1) (D.cochain.d i (z.1,z.2))) =
      -(B.cochain.d i z.1 + F.app (i+1) z.2) :=
    actualNativeConePredNegativeFirst_read31 f (i+1) (D.cochain.d i (z.1,z.2))
  rw [actualNativeConePredShiftInput_projection31 f i z.1 z.2, sub_zero,
    actualNativeConePredNegativeFirst_read31 f i (z.1,z.2), map_neg,
    actualNativeConePredShiftInput_d31 D i (z.1,z.2), map_neg, hd, neg_neg]
  change F.app (i+1) z.2 = -(B.cochain.d i z.1) +
    (B.cochain.d i z.1 + F.app (i+1) z.2)
  rw [← add_assoc,neg_add_cancel,zero_add]

#print axioms actualNativeConePredNegativeFirst_read31
#print axioms actualNativeConePred_comp_nativeNull31

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
