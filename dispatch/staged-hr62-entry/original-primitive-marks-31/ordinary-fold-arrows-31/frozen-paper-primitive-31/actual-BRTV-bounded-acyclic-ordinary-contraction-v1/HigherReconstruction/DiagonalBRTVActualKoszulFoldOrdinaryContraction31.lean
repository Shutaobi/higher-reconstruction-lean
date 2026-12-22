import HigherReconstruction.DiagonalBRTVActualBoundedAcyclicHomotopy31

/-! The degree minus one map corrects the same native underlying total
d, before adding the original strict K action h. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
open DiagonalEnriched (Acyclic)
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)
variable (h : Acyclic A.base.cochain) (hp : ∀ n, Module.Projective (P k I) (A.base.cochain.X n))

theorem foldOrdinaryContract31 :
    foldTotalD31 A * foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) +
      foldTotalHom31 (boundedAcyclicHomotopy31 A.base h hp) * foldTotalD31 A = 1 := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  let H := boundedAcyclicHomotopy31 A.base h hp
  change foldTotalD31 A (foldTotalHom31 H (foldTotalIn31 A i x)) +
    foldTotalHom31 H (foldTotalD31 A (foldTotalIn31 A i x)) = foldTotalIn31 A i x
  rw [foldTotalHom_on31,foldTotalD_on31,foldTotalD_on31,foldTotalHom_on31]
  rw [← foldTotalIn_cast31 A (boundedAcyclicHomotopy_target31 i)
      (A.base.cochain.d (target i (-1)) (H i x)),
    ← foldTotalIn_cast31 A (boundedAcyclicHomotopy_succ_target31 i)
      (H (i+1) (A.base.cochain.d i x))]
  dsimp only [H]
  rw [boundedAcyclicHomotopy_d_cast31,boundedAcyclicHomotopy_succ_cast31,
    boundedAcyclicRetract_onD31,boundedAcyclicRetract_read31,← map_add,sub_add_cancel]

#print axioms foldOrdinaryContract31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
