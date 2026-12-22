import HigherReconstruction.DiagonalKSThrough
import HigherReconstruction.DiagonalTargetSplit
noncomputable section
namespace HigherReconstruction.PointRecovery.KS
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts)
universe u v w z
variable {A : Type u} [CommRing A] {p : Periodic A}
  {U V W Z : Probe A p} {i j n q t l : ℤ}
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 100000

open DiagonalPowerBoxes
variable {k : Type u} [Field k] {I : Type v}
    {a : Periodic (R k I)} {L K : Probe (R k I) a}

theorem through_retract (h : Retracts L K) :
    ∃ (B : Type) (_ : Fintype B), Nonempty (Through L K B) := by
  obtain ⟨B,inst,d,f,g,hf,hg,H₀,hH⟩ := h
  let F : ∀ i, ZMap L K (d i) := fun i => ⟨f i,hf i⟩
  let G : ∀ i, ZMap K L (-d i) := fun i => ⟨g i,hg i⟩
  refine ⟨B,inst,⟨d,fun i => - d i,fun i => neg_add_cancel (d i),
      fun i => cls (H L K) _ (F i),fun i => cls (H K L) _ (G i),?_⟩⟩
  simp only [comp_cls]
  rw [← map_sum,ident,cls_eq,Submodule.coe_sum]
  have ht := boundary_at (D:=H L L) (n:=-1)
  norm_num at ht
  exact (ht _).mpr ⟨H₀,hH.symm⟩

#print axioms through_retract
end HigherReconstruction.PointRecovery.KS
end
