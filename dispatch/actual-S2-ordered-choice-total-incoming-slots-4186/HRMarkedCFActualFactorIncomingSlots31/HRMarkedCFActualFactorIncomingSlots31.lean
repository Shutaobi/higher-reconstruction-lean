import HigherReconstruction.DiagonalAngularFaceParametricProduct
import HigherReconstruction.HHAngularCFPacket

/-! Read the actual factor's incoming arrows in the same reverse-slot
order as the CF evaluation. In the genuine two-ground zero-aerial
factor this list is empty, without creating any dummy graph. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
open Motion.Stokes.Configuration
variable {a m : ℕ}

def cfActualFactorIncomingSlots31 : (T : Factor a m) → (Fin a ⊕ Fin m) → List T.Axis
  | .ground, _ => []
  | .graph G, v => Motion.Stokes.Configuration.arrival G v

theorem cfActualFactorIncomingSlots_mem31 (T : Factor a m)
    (v : Fin a ⊕ Fin m) (i : T.Axis) :
    i ∈ cfActualFactorIncomingSlots31 T v ↔ (T.edge i).2 = v := by
  cases T with
  | ground => exact Fin.elim0 (show Fin 0 from i)
  | graph G =>
    change i ∈ Motion.Stokes.Configuration.arrival G v ↔ G.dst i = v
    simp [Motion.Stokes.Configuration.arrival]
    intro _
    exact slots_total (show Slot _ _ from i)

theorem cfActualFactorIncomingSlots_nodup31 (T : Factor a m)
    (v : Fin a ⊕ Fin m) : (cfActualFactorIncomingSlots31 T v).Nodup := by
  cases T with
  | ground => exact List.nodup_nil
  | graph G =>
    change (Motion.Stokes.Configuration.arrival G v).Nodup
    exact slots_unique.filter _

#print axioms cfActualFactorIncomingSlots_mem31
#print axioms cfActualFactorIncomingSlots_nodup31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.ParametricFace
