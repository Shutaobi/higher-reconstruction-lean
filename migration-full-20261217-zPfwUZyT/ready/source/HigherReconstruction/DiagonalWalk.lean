import HigherReconstruction.DiagonalGraphWords
import HigherReconstruction.DiagonalGraphSingleton
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
open Characteristic.Upper DiagonalRight DiagonalTower DiagonalCurved DiagonalWeights
  FormalDiagonalHessian DiagonalEnriched DiagonalDGA
open DiagonalClasses (cycles cls cls_eq cls_pick pick congr_two exacts onCycles onH onH_bij onH_cls)
universe u v w
variable {k : Type u} [Field k] {S : Type w} {i j n : ℤ}
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
namespace Table
universe a b c
variable {T : Type a} {J : Type b} {K : Type c}
    {L : Table.{u,v,w} k S} {M : Table.{u,v,a} k T}
    {U V W Z : S} {q t l : ℤ}


/-- A composable word of homogeneous arrows, written in the
multiplication order (last arrow first). The weight subtracts one
per letter. Arrows in every degree are allowed. -/
inductive Walk (L : Table.{u,v,w} k S) : S → S → Type (max v w)
  | nil (x : S) : Walk L x x
  | cons {x y z : S} {p : ℤ} (f : (L.hom y z).X p) (t : Walk L x y) : Walk L x z

namespace Walk
variable {x y z : S} {p : ℤ}
def deg {x y : S} (a : Walk L x y) : ℤ :=
  Walk.rec (motive:=fun _ _ => ℤ) 0 (fun {_ _ p} _ _ ih => p-1 + ih) a

@[simp] theorem deg_nil (x : S) : (nil (L:=L) x).deg = 0 := rfl
@[simp] theorem deg_cons (f : (L.hom y z).X p) (t : Walk L x y) :
    (cons f t).deg = p-1 + t.deg := rfl

def append {y z : S} (v : Walk L y z) : Walk L x y → Walk L x z :=
  Walk.rec (motive:=fun z _ => Walk L x y → Walk L x z)
    (fun u => u) (fun a _ ih u => .cons a (ih u)) v

@[simp] theorem append_nil (u : Walk L x y) : (nil y).append u = u := rfl
@[simp] theorem append_cons (a : (L.hom z U).X p) (v : Walk L y z) (u : Walk L x y) :
    (cons a v).append u = cons a (v.append u) := rfl

theorem deg_append (v : Walk L y z) (u : Walk L x y) :
    (v.append u).deg = v.deg + u.deg := by
  induction v with
  | nil => simp
  | cons a t ih => rw [append_cons,deg_cons,deg_cons,ih,add_assoc]

def map (A : L.Embedding M) {x y : S} (v : Walk L x y) : Walk M (A.obj x) (A.obj y) :=
  Walk.rec (motive:=fun y _ => Walk M (A.obj x) (A.obj y))
    (.nil (A.obj x)) (fun a _ ih => .cons (A.push _ _ _ a) ih) v

@[simp] theorem map_nil (A : L.Embedding M) (x : S) :
    (nil x).map A = nil (A.obj x) := rfl
@[simp] theorem map_cons (A : L.Embedding M) (a : (L.hom y z).X p) (u : Walk L x y) :
    (cons a u).map A = cons (A.push _ _ _ a) (u.map A) := rfl

variable (A : L.Embedding M)
@[simp] theorem deg_map (v : Walk L x y) : (v.map A).deg = v.deg := by
  induction v with
  | nil => rfl
  | cons a t ih => rw [map_cons,deg_cons,deg_cons,ih]

theorem map_append (v : Walk L y z) (u : Walk L x y) :
    (v.append u).map A = (v.map A).append (u.map A) := by
  induction v with
  | nil => rfl
  | cons a t ih => rw [append_cons,map_cons,map_cons,append_cons,ih]

#print axioms deg_append
#print axioms map_append
end Walk
end Table
end HigherReconstruction.PointRecovery.Morita
end
