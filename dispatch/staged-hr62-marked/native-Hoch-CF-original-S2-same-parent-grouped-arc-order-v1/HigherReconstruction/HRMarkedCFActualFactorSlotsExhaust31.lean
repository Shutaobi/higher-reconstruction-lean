import HigherReconstruction.HRMarkedCFActualFactorSlots31

/-! All actual arrows of a factor, with no repetitions. The ground
factor uses its empty index and the graph factor the original slots. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
variable {a m : ℕ}

theorem cfActualFactorSlots_mem31 (T : Factor a m) (i : T.Axis) :
    i ∈ cfActualFactorSlots31 T := by
  cases T with
  | ground => exact Fin.elim0 (show Fin 0 from i)
  | graph G => exact slots_total (show Slot _ _ from i)

theorem cfActualFactorSlots_nodup31 (T : Factor a m) :
    (cfActualFactorSlots31 T).Nodup := by
  cases T with
  | ground => exact List.nodup_nil
  | graph G => exact slots_unique

#print axioms cfActualFactorSlots_mem31
#print axioms cfActualFactorSlots_nodup31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
