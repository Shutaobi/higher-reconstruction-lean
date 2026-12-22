import HigherReconstruction.PeifferContactMotion

/-! # Project the big disk along surplus pairs; the retained map is split onto -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries Axis.Residual Axis.Residual.Small
open scoped Classical
namespace Split
universe u
variable {k I J U V : Type u} [Field k] [Fintype I] [DecidableEq I] [Fintype J]
  [Fintype U] [DecidableEq U] [Fintype V]
  (A : Split k I J) (B : Split k U V)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4200

variable (f : V ↪ J)
  (e : MvPowerSeries A.residual k ≃ₐ[k] MvPowerSeries B.residual k)
  (r : (MvPowerSeries B.residual k)ˣ)

def chooseSlot (j : J) : Option V :=
  if h : ∃ i, f i = j then some (Classical.choose h) else none

omit [Fintype J] in
theorem chooseSlot_in (i : V) : chooseSlot f (f i) = some i := by
  have h : ∃ a, f a = f i := ⟨i,rfl⟩
  rw [chooseSlot,dif_pos h,f.injective (Classical.choose_spec h)]

def project := A.motion B (chooseSlot f) e (r : MvPowerSeries B.residual k)
def restore := B.motion A (fun i => some (f i)) e.symm (e.symm ↑(r⁻¹))

theorem project_y (i : V) :
    A.project B f e r (X (A.y (f i))) = B.inc r * X (B.y i) := by
  rw [project,motion_y,chooseSlot_in]
  rfl

theorem project_w (i : V) :
    A.project B f e r (X (A.w (f i))) = B.inc r * X (B.w i) := by
  rw [project,motion_w,chooseSlot_in]
  rfl

theorem project_drop {j : J} (h : ¬ ∃ i, f i = j) :
    A.project B f e r (X (A.y j)) = 0 := by
  simp only [project,motion_y,chooseSlot,dif_neg h,Option.map_none,axis,mul_zero]

theorem project_base (x : MvPowerSeries A.residual k) :
    A.project B f e r (A.inc x) = B.inc (e x) := A.motion_base B _ _ _ _

theorem undo {x : MvPowerSeries I k} {y : MvPowerSeries U k}
    (h : A.project B f e r x = B.inc r * y) :
    A.project B f e r (A.inc (e.symm ↑(r⁻¹)) * x) = y := by
  rw [map_mul,project_base,AlgEquiv.apply_symm_apply,h,← mul_assoc,←map_mul,
    Units.inv_mul,map_one,one_mul]

theorem section_map (o : A.o.isSome = B.o.isSome) :
    (A.project B f e r).comp (A.restore B f e r) = AlgHom.id k (MvPowerSeries U k) := by
  apply disk_ext
  refine B.cases_axis _ ?_ ?_ ?_ ?_
  · intro i
    rw [AlgHom.comp_apply,restore,motion_y]
    exact A.undo B f e r (A.project_y B f e r i)
  · intro i
    rw [AlgHom.comp_apply,restore,motion_w]
    exact A.undo B f e r (A.project_w B f e r i)
  · intro i hi
    rw [AlgHom.comp_apply,restore,motion_axis _ _ _ _ _ hi]
    have h : axis k B.o = X i := congrArg (axis k) hi.symm
    have w := A.motion_odd B (chooseSlot f) e (r : MvPowerSeries B.residual k) o
    rw [h] at w
    exact A.undo B f e r w
  · intro i
    rw [AlgHom.comp_apply,←inc_var B i,restore,motion_base,project_base,
      AlgEquiv.apply_symm_apply]
    rfl

theorem onto (o : A.o.isSome = B.o.isSome) : Function.Surjective (A.project B f e r) :=
  fun x => ⟨A.restore B f e r x, DFunLike.congr_fun (A.section_map B f e r o) x⟩

#print axioms project_drop
#print axioms onto
end Split
end HigherReconstruction.Characteristic.K.HExt.Polar

