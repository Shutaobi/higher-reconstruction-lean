import HigherReconstruction.DiagonalBRTVUnfold
import HigherReconstruction.LaurentEvaluateOne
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



namespace Z2
open DiagonalRect LaurentEvaluateOne
variable {A : Type v} [CommRing A] {p : Periodic A}
    {U V W : Probe A p} {r m : ℤ}
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 150000

/-- A finite homogeneous basis. Only the residue of each recorded
integer modulo two enters an ordinary matrix's support. -/
structure Shape where
  idx : Type
  [fin : Fintype idx]
  w : idx → ℤ

attribute [instance] Shape.fin

def shape (U : Probe A p) : Shape := ⟨U.frame.idx,U.frame.w⟩

namespace Shape
variable (s t : Shape) (A : Type v) [CommRing A]

def entries (n : ℤ) : Submodule A (Matrix t.idx s.idx A) where
  carrier := {x | ∀ a b, 2*((n+t.w a-s.w b)/2) ≠ n+t.w a-s.w b → x a b = 0}
  zero_mem' := fun _ _ _ => rfl
  add_mem' {x y} hx hy a b h := by rw [Matrix.add_apply,hx a b h,hy a b h,zero_add]
  smul_mem' c x hx a b h := by rw [Matrix.smul_apply,hx a b h,smul_zero]

theorem parity (x : Matrix t.idx s.idx A) (n : ℤ) :
    x ∈ s.entries t A n ↔ ∀ a b, (n+t.w a)%2 ≠ s.w b%2 → x a b = 0 := by
  constructor
  · intro h a b e;exact h a b (by omega)
  · intro h a b e;exact h a b (by omega)

theorem periodic (n : ℤ) : s.entries t A (n+2) = s.entries t A n := by
  apply Submodule.ext
  intro x
  rw [parity,parity]
  simp only [show ∀ z : ℤ, (n+2+z)%2 = (n+z)%2 by intro z;omega]
end Shape

def matrix (x : Ar U V n) : Matrix V.frame.idx U.frame.idx A := Matrix.of fun a b =>
  evalOne A (V.frame.b.repr (x.val (U.frame.b b)) a)

theorem value (x : Ar U V n) (a : V.frame.idx) (b : U.frame.idx) :
    matrix x a b = evalOne A (V.frame.b.repr (x.val (U.frame.b b)) a) := rfl

theorem mono (x : Ar U V n) (a : V.frame.idx) (b : U.frame.idx) :
    Mono (n+V.frame.w a-U.frame.w b) (V.frame.b.repr (x.val (U.frame.b b)) a) := by
  have h : rect U.frame.b U.frame.w V.frame.b V.frame.w n x.val :=
    (SetLike.ext_iff.mp (parts U.frame V.frame n) x.val).mp x.property
  exact h a b

theorem grade (x : Ar U V n) :
    matrix x ∈ (shape U).entries (shape V) A n := by
  intro a b h
  rw [value,(mono x a b).odd_zero h,map_zero]

#print axioms Shape.periodic
#print axioms grade

end Z2
end HigherReconstruction.PointRecovery.Morita
end
