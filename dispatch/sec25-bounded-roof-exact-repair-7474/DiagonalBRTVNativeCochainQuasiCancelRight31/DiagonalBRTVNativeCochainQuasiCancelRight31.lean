import HigherReconstruction.DiagonalTowerComplex

/-! For the native elementwise Quasi, cancellation of the target
quasi map retains the very given raw chain composite. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open DiagonalTower
universe u
variable {R : Type u} [CommRing R]

theorem actualNativeCochainQuasiCancelRight31 {A B C : Cochain.{u,u} R}
    (f : Chain A B) (g : Chain B C) (hg : Quasi g) (hgf : Quasi (Chain.comp g f)) :
    Quasi f := by
  constructor
  · intro i b hb
    have hC : C.d (i+1) (g.app (i+1) b) = 0 := by rw [g.comm, hb, map_zero]
    obtain ⟨a,ha,w,hw⟩ := hgf.lift i (g.app (i+1) b) hC
    have hB : B.d (i+1) (b - f.app (i+1) a) = 0 := by
      rw [map_sub, hb, f.comm, ha, map_zero, sub_zero]
    have hCW : C.d i w = g.app (i+1) (b - f.app (i+1) a) := by
      rw [map_sub]
      apply (eq_sub_iff_add_eq).2
      exact (add_comm _ _).trans hw
    obtain ⟨z,hz⟩ := hg.detect i _ hB ⟨w,hCW⟩
    refine ⟨a,ha,z,?_⟩
    rw [hz]
    exact (add_comm (f.app (i+1) a) (b - f.app (i+1) a)).trans
      (sub_add_cancel b (f.app (i+1) a))
  · rintro i a ha ⟨w,hw⟩
    apply hgf.detect i a ha
    exact ⟨g.app i w, (g.comm i w).trans (congrArg (g.app (i+1)) hw)⟩

#print axioms actualNativeCochainQuasiCancelRight31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
