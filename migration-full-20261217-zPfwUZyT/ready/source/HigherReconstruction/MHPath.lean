import HigherReconstruction.MHObject

/-!
# Strict paths preserve the induced comparison in every cohomological degree
-/
noncomputable section
namespace HigherReconstruction.PCDual.Handoff
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.HHPrimitive
open HigherReconstruction.PeifferBar
open HigherReconstruction.PeifferBar.Adjoined
open HigherReconstruction.HHBarMap.DGSide
open Ordinary GZ.Jacobi
open scoped Classical
universe u
variable {k : Type u} [Field k] {S T U : DG k}

def path : {S T : DG k} → DG.Zigzag S T → COS.Zigzag (obj S) (obj T)
  | _,_,.nil S => .nil (obj S)
  | _,_,.fwd p f => .fwd (path p) (edge f)
  | _,_,.bwd p f => .bwd (path p) (edge f)

theorem edge_comm (f : DG.Arrow S T) (i : ℤ) (x : (whole S.gr).H i) :
    (edge f).equiv i (coho S i x) = coho T i (f.equiv i x) := onH f.toMap i x

theorem path_comm (p : DG.Zigzag S T) (i : ℤ) (x : (whole S.gr).H i) :
    (path p).equiv i (coho S i x) = coho T i (p.equiv i x) := by
  induction p with
  | nil => rw [path,COS.Zigzag.equiv_nil,DG.Zigzag.equiv];rfl
  | fwd p f ih =>
    rw [path,COS.Zigzag.equiv_fwd,DG.Zigzag.equiv,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,ih,edge_comm]
  | bwd p f ih =>
    rw [path,COS.Zigzag.equiv_bwd,DG.Zigzag.equiv,LinearEquiv.trans_apply,
      LinearEquiv.trans_apply,ih]
    apply ((edge f).equiv i).injective
    rw [LinearEquiv.apply_symm_apply,edge_comm,LinearEquiv.apply_symm_apply]

theorem path_zero (p : DG.Zigzag S T) (x : Coh.H S) :
    (path p).equiv 0 (coho S 0 x) = coho T 0 (Coh.along p x) := by
  rw [Coh.along_to_linear,path_comm]

#print axioms path_comm
#print axioms path_zero
end HigherReconstruction.PCDual.Handoff
