import HigherReconstruction.DiagonalBRTVActualKoszulFoldParityProjectedMap31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldFramedBlockDiff31

/-! Matrix coordinates of arbitrary parity-projected maps of actual
folded modules. Extend the old named bases without changing an object. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}
variable {A B C : KoszulBounded31 F}
variable (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i))
  (hB : ∀ i, Module.Projective (P k I) (B.base.cochain.X i))
  (hC : ∀ i, Module.Projective (P k I) (C.base.cochain.X i))

def foldFramedProjectedBlock31
    (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B) (p q : ℤ) :
    Matrix (foldFramedIndex31 B q) (foldFramedIndex31 A p) (P k I) :=
  LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q) (foldParityProjectedMap31 f p q)

theorem foldFramedProjectedBlock_add31 (f g : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (p q : ℤ) :
    foldFramedProjectedBlock31 hA hB (f+g) p q =
      foldFramedProjectedBlock31 hA hB f p q + foldFramedProjectedBlock31 hA hB g p q := by
  unfold foldFramedProjectedBlock31
  rw [foldParityProjectedMap_add31]
  exact (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)).map_add _ _

theorem foldFramedProjectedBlock_sub31 (f g : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (p q : ℤ) :
    foldFramedProjectedBlock31 hA hB (f-g) p q =
      foldFramedProjectedBlock31 hA hB f p q - foldFramedProjectedBlock31 hA hB g p q := by
  unfold foldFramedProjectedBlock31
  rw [foldParityProjectedMap_sub31]
  exact map_sub (LinearMap.toMatrix (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q)).toLinearMap _ _

theorem foldFramedProjectedBlock_comp31
    (f : foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 B)
    (g : foldTotalCarrier31 B →ₗ[P k I] foldTotalCarrier31 C) (p q t : ℤ)
    (h : (foldParityProject31 B q).comp f = f.comp (foldParityProject31 A p)) :
    foldFramedProjectedBlock31 hA hC (g.comp f) p t =
      foldFramedProjectedBlock31 hB hC g q t * foldFramedProjectedBlock31 hA hB f p q := by
  unfold foldFramedProjectedBlock31
  rw [foldParityProjectedMap_comp31 f g p q t h,
    LinearMap.toMatrix_comp (foldFramedBasis31 A hA p) (foldFramedBasis31 B hB q) (foldFramedBasis31 C hC t)]

theorem foldFramedProjectedBlock_id31 (p : ℤ) :
    foldFramedProjectedBlock31 hA hA (LinearMap.id : Module.End (P k I) (foldTotalCarrier31 A)) p p = 1 := by
  unfold foldFramedProjectedBlock31
  rw [foldParityProjectedMap_id31,LinearMap.toMatrix_id]

theorem foldFramedProjectedBlock_D31 (p q : ℤ) (e : q%2=(p+1)%2) :
    foldFramedProjectedBlock31 hA hA (foldTotalCurved31 A) p q = foldFramedDBlock31 A hA p q e := by
  unfold foldFramedProjectedBlock31 foldFramedDBlock31
  rw [foldParityProjectedMap_D31 p q e]

theorem foldFramedProjectedBlock_strictZero31 (f : A ⟶ B) (p : ℤ) :
    foldFramedProjectedBlock31 hA hB (foldTotalMap31 f) p p =
      foldFramedBlock31 hA hB (ofChain (A:=A.base) (B:=B.base) f.val).val p p (by rw [add_zero]) := by
  unfold foldFramedProjectedBlock31 foldFramedBlock31
  rw [foldParityProjectedMap_strict31,foldParityRangeHom_strictZero31]

#print axioms foldFramedProjectedBlock_add31
#print axioms foldFramedProjectedBlock_sub31
#print axioms foldFramedProjectedBlock_comp31
#print axioms foldFramedProjectedBlock_id31
#print axioms foldFramedProjectedBlock_D31
#print axioms foldFramedProjectedBlock_strictZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
