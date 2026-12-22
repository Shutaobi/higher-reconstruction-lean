import HigherReconstruction.PeifferNodeAxisMap

/-! # Recover the residual series in k[[s]] by erasing the three named directions -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open MvPowerSeries FormalCoordinateErasure
universe u
theorem at_head {A B : Type u} [CommRing A] [CommRing B] (f : PowerSeries A →+* B)
    (h : f PowerSeries.X = 0) (x : PowerSeries A) :
    f x = f (PowerSeries.C (PowerSeries.constantCoeff x)) := by
  conv_lhs => rw [PowerSeries.eq_X_mul_shift_add_const x]
  rw [map_add,map_mul,h,zero_mul,zero_add]

namespace Marking
variable {k I : Type u} [Field k] [Fintype I] [DecidableEq I]
  {b : I → MvPowerSeries I k} (m : Marking b)
set_option maxHeartbeats 900000

def retract (x : Residual.Disk k) : O k :=
  PowerSeries.constantCoeff (PowerSeries.constantCoeff (PowerSeries.constantCoeff x))

theorem disk_erase (x : Residual.Disk k) :
    erase m.project (m.disk x) = m.disk (Sing.baseLine (retract x)) := by
  let q := (erase m.project).comp m.disk.toRingHom
  have w : q PowerSeries.X = 0 := by
    change erase m.project (m.disk PowerSeries.X) = 0
    simp [disk_w,project]
  have u : (q.comp PowerSeries.C) PowerSeries.X = 0 := by
    change erase m.project (m.disk (PowerSeries.C PowerSeries.X)) = 0
    simp [disk_u,project]
  have v : ((q.comp PowerSeries.C).comp PowerSeries.C) PowerSeries.X = 0 := by
    change erase m.project (m.disk (PowerSeries.C (PowerSeries.C PowerSeries.X))) = 0
    simp [disk_v,project]
  change q x = _
  rw [at_head q w x]
  exact (at_head _ u _).trans ((at_head _ v _).trans (m.erase_line _))

def residual : MvPowerSeries I k := X (m.e (s k)) * b (m.e (s k))
def body : O k := retract (m.disk.symm m.residual)

theorem erased_residual : erase m.project m.residual = m.residual := by
  unfold residual
  rw [map_mul,erase_X,if_neg m.away]
  have e : erase m.project (b (m.e (s k))) = b (m.e (s k)) := by
    apply Characteristic.K.Axis.Residual.Small.erase_whole
    intro t ht
    obtain ⟨j,rfl⟩ := m.e.surjective t
    exact m.rest j (fun h => m.away (h ▸ ht))
  rw [e]

theorem named : m.disk (Sing.baseLine m.body) = m.residual := by
  rw [body,← disk_erase,m.disk.apply_symm_apply,erased_residual]

#print axioms disk_erase
#print axioms erased_residual
#print axioms named
end Marking
end HigherReconstruction.ResidueDual.Node.Chart

