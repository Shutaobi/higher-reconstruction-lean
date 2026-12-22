import HigherReconstruction.DiagonalBRTVActualKoszulFiniteCell31
import HigherReconstruction.DiagonalBRTVActualKFreeExtension31

/-! Evaluation of an actual finite strict K cell into a strict
bounded module. The original free generators map to the prescribed
cycles in their literal degree, including when the target is a
genuine mapping cone. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (q : ℤ) (r : ℕ)
variable (z : (Fin r → P k I) →ₗ[P k I] ↥(LinearMap.ker (A.base.cochain.d q)))

def nativeKoszulPlainCellCycleApp31 (i : ℤ) :
    (nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain.X i →ₗ[P k I]
      ↥(LinearMap.ker (A.base.cochain.d i)) :=
  if e : i=q then
    by subst i; exact z.comp (nativeKoszulPlainCellTop31 q r).toLinearMap
  else 0

theorem nativeKoszulPlainCellCycleApp_top31 (a : Fin r → P k I) :
    nativeKoszulPlainCellCycleApp31 A q r z q ((nativeKoszulPlainCellTop31 q r).symm a) = z a := by
  unfold nativeKoszulPlainCellCycleApp31
  rw [dif_pos rfl]
  exact congrArg z ((nativeKoszulPlainCellTop31 q r).apply_symm_apply a)

def nativeKoszulPlainCellCycleChain31 :
    Chain (nativeKoszulPlainCell31 (k:=k) (I:=I) q r).cochain A.base.cochain where
  app i := (LinearMap.ker (A.base.cochain.d i)).subtype.comp (nativeKoszulPlainCellCycleApp31 A q r z i)
  comm i x := by
    change A.base.cochain.d i (nativeKoszulPlainCellCycleApp31 A q r z i x).val =
      ((LinearMap.ker (A.base.cochain.d (i+1))).subtype.comp
        (nativeKoszulPlainCellCycleApp31 A q r z (i+1))) 0
    rw [map_zero]
    exact (nativeKoszulPlainCellCycleApp31 A q r z i x).property

def nativeKoszulCellCycleMap31 : nativeKoszulCell31 (F:=F) q r ⟶ A :=
  actualKFreeExtension31 (nativeKoszulPlainCell31 q r) A (nativeKoszulPlainCellCycleChain31 A q r z)

theorem nativeKoszulCellCycleMap_top31 (a : Fin r → P k I) :
    (nativeKoszulCellCycleMap31 A q r z).val.app q (nativeKoszulCellTopCycle31 q r a) = (z a).val := by
  change (actualKFreeExtensionChain31 (nativeKoszulPlainCell31 q r) A
      (nativeKoszulPlainCellCycleChain31 A q r z)).app q (nativeKoszulCellTopCycle31 q r a) = _
  rw [actualKFreeExtensionChain_read31]
  change (nativeKoszulPlainCellCycleApp31 A q r z q ((nativeKoszulPlainCellTop31 q r).symm a)).val +
      actualKoszulHPrev31 A q ((nativeKoszulPlainCellCycleChain31 A q r z).app (q+1) 0) = (z a).val
  rw [nativeKoszulPlainCellCycleApp_top31,map_zero,map_zero,add_zero]

#print axioms nativeKoszulPlainCellCycleApp_top31
#print axioms nativeKoszulCellCycleMap31
#print axioms nativeKoszulCellCycleMap_top31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
