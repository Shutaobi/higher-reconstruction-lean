import HigherReconstruction.DiagonalGraphBook
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
universe z
variable {J : Type z}


namespace Terms
variable {D E F : Cochain.{u,v} k} {d : List ℤ}


/-- Ordered homogeneous inputs. A cochain of Hochschild degree
zero on n letters has internal output degree Σ |aᵢ| − n. -/
def Inputs (D : Cochain.{u,v} k) : List ℤ → Type v
  | [] => PUnit
  | i :: d => D.X i × Inputs D d

def wt : List ℤ → ℤ
  | [] => 0
  | i :: d => i-1 + wt d

def move (f : Chain D E) : ∀ d, Inputs D d → Inputs E d
  | [],_ => PUnit.unit
  | i::d,x => ((f.app i x.1), move f d x.2)

theorem move_comp (f : Chain D E) (g : Chain E F) (x : Inputs D d) :
    move (g.comp f) d x = move g d (move f d x) := by
  induction d with
  | nil => rfl
  | cons i d ih =>
    simp only [move,Chain.comp,LinearMap.comp_apply]
    exact Prod.ext rfl (ih _)

theorem move_id (x : Inputs D d) : move (Chain.id D) d x = x := by
  induction d with
  | nil => rfl
  | cons i d ih => exact Prod.ext rfl (ih x.2)

abbrev Output (D : Cochain.{u,v} k) := ∀ d, Inputs D d → D.X (wt d)

def Along (f : Chain D E) (c : Output D) (e : Output E) : Prop :=
  ∀ d x, f.app (wt d) (c d x) = e d (move f d x)

theorem Along.trans {f : Chain D E} {g : Chain E F}
    {c : Output D} {e : Output E} {h : Output F}
    (a : Along f c e) (b : Along g e h) : Along (g.comp f) c h := by
  intro d x
  rw [move_comp,Chain.comp,LinearMap.comp_apply,a d x,b]

theorem Along.ident {c e : Output D} (a : Along (Chain.id D) c e) : c = e := by
  funext d x
  exact (a d x).trans (congrArg (e d) (move_id x))

theorem Along.unique {f : Chain D E} {c c' : Output D} {e : Output E}
    (a : Along f c e) (b : Along f c' e) (q : ∀ n, Function.Injective (f.app n)) :
    c = c' := by
  funext d x
  exact q _ ((a d x).trans (b d x).symm)

#print axioms Along.trans
#print axioms Along.unique
end Terms
end HigherReconstruction.PointRecovery.Morita
end
