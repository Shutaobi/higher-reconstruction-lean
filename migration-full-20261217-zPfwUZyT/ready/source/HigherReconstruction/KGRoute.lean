import HigherReconstruction.KGArrow
import HigherReconstruction.DiagonalEnhancementRestrict
import HigherReconstruction.DiagonalMoritaTransport

/-! A pointed route in dg enhancements determines a strict zigzag of actual total dg algebras. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Assemble
open DiagonalTower DiagonalWeights DiagonalDGA HHPrimitive HHBarMap HHBarMap.DGSide BarCoderivation
open scoped DirectSum
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800
set_option synthInstance.maxHeartbeats 130000
variable {k : Type u} [Field k] (A : DiagonalDGA.Algebra.{u,u} k) {i j l n : ℤ}

attribute [local instance] ring alg

variable {A} {B : DiagonalDGA.Algebra.{u,u} k} {P Q : COS.AlgebraDG k}

def reverse : {X Y : COS.AlgebraDG k} → COS.Zigzag X Y → COS.Zigzag Y X
  | _,_,.nil X => .nil X
  | _,_,.fwd p e => ((COS.Zigzag.nil _).bwd e).concat (reverse p)
  | _,_,.bwd p e => ((COS.Zigzag.nil _).fwd e).concat (reverse p)

theorem assembled (h : Morita.Zigzag A B) : Nonempty (COS.Zigzag (dg A) (dg B)) := by
  induction h with
  | right f h => exact ⟨(COS.Zigzag.nil _).fwd ((ofIndexed f).edge (indexed_test f h))⟩
  | symm h ih => exact ⟨reverse ih.some⟩
  | trans h g ih ig => exact ⟨ih.some.concat ig.some⟩

variable {C D : Morita.Category.{u,u,v} k} {x : C.Obj} {y : D.Obj}

theorem pointed (r : Route C D) (h : r.carries x y) :
    Nonempty (COS.Zigzag (dg (C.dg.atLabel x)) (dg (D.dg.atLabel y))) :=
  assembled ((r.restrict (fun _ : Unit => x) (fun _ => y) (fun _ => h)).ends ())

theorem identified (r : Route C D) (h : r.carries x y)
    (s : Sheet (C.dg.atLabel x) P) (t : Sheet (D.dg.atLabel y) Q)
    (hs : s.Test) (ht : t.Test) : Nonempty (COS.Zigzag P Q) :=
  ⟨(((COS.Zigzag.nil P).bwd (s.edge hs)).concat (pointed r h).some).fwd (t.edge ht)⟩

#print axioms assembled
#print axioms pointed
#print axioms identified

end HigherReconstruction.PointRecovery.Morita.Assemble
