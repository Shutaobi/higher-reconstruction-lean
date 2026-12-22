import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31
import HigherReconstruction.DiagonalBRTVBoundedAcyclicProjectiveContraction31

/-! The genuine indexed contracting homotopy of the actual underlying
bounded cochain complex, acting on the same Fold total carrier. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (C : FoldIndexContraction31 A.base)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

def foldOrdContractionTotal31 : Module.End (P k I) (foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    (foldTotalIn31 A (i-1)).comp ((C.h (i-1)).comp
      (castComponent A.base (show i=(i-1)+1 by omega)))

theorem foldOrdContractionTotal_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldOrdContractionTotal31 A C (foldTotalIn31 A i x) =
      foldTotalIn31 A (i-1) (C.h (i-1) (castComponent A.base (show i=(i-1)+1 by omega) x)) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 A (j-1)).comp ((C.h (j-1)).comp
      (castComponent A.base (show j=(j-1)+1 by omega)))) i x

theorem foldOrdContractionTotal_succ31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    foldOrdContractionTotal31 A C (foldTotalIn31 A (i+1) x) = foldTotalIn31 A i (C.h i x) := by
  simpa only [add_sub_cancel_right] using foldOrdContractionTotal_on31 A C (i+1) x

theorem foldOrdContractionTotal_law31 :
    (foldTotalD31 A).comp (foldOrdContractionTotal31 A C) +
      (foldOrdContractionTotal31 A C).comp (foldTotalD31 A) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  obtain ⟨j,rfl⟩ : ∃ j : ℤ, i=j+1 := ⟨i-1,by omega⟩
  intro x
  change foldTotalD31 A (foldOrdContractionTotal31 A C (foldTotalIn31 A (j+1) x)) +
    foldOrdContractionTotal31 A C (foldTotalD31 A (foldTotalIn31 A (j+1) x)) =
      foldTotalIn31 A (j+1) x
  rw [foldOrdContractionTotal_succ31,foldTotalD_on31,foldTotalD_on31,foldOrdContractionTotal_succ31,
    ← map_add,C.law]

#print axioms foldOrdContractionTotal_on31
#print axioms foldOrdContractionTotal_succ31
#print axioms foldOrdContractionTotal_law31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
