import HigherReconstruction.DiagonalDGA
import HigherReconstruction.DiagonalEnrichedBoundaries
/-! The actual subcomplex eBe of an arbitrary dg algebra with a
strictly closed idempotent. Its new unit is e, not the old unit. -/

noncomputable section
namespace HigherReconstruction.Characteristic.Corner
open DiagonalTower DiagonalDGA DiagonalWeights DiagonalTensor DiagonalEnriched
universe u v
variable {k : Type u} [Field k] {B C : DiagonalDGA.Algebra.{u,v} k}
  {i j n r s : ℤ}
set_option maxHeartbeats 500000

structure Idem (B : DiagonalDGA.Algebra.{u,v} k) where
  e : B.c.X 0
  d : B.c.d 0 e = 0
  sq : B.m (zero_add 0) e e = e

namespace Idem
variable (P : Idem B)
def left (i : ℤ) := B.m (zero_add i) P.e
def right (i : ℤ) := (B.m (add_zero i)).flip P.e
def part (i : ℤ) : Submodule k (B.c.X i) where
  carrier := { x | P.left i x = x ∧ P.right i x = x }
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨by rw [map_add,a,c],by rw [map_add,b,d]⟩
  smul_mem' := by
    rintro r x ⟨a,b⟩
    exact ⟨by rw [map_smul,a],by rw [map_smul,b]⟩

theorem left_d (i : ℤ) (x : B.c.X i) :
    B.c.d i (P.left i x) = P.left (i+1) (B.c.d i x) := by
  rw [left,B.leibniz,P.d,map_zero,LinearMap.zero_apply,zero_add]
  rfl

theorem right_d (i : ℤ) (x : B.c.X i) :
    B.c.d i (P.right i x) = P.right (i+1) (B.c.d i x) := by
  rw [right,LinearMap.flip_apply,B.leibniz,P.d,map_zero,twist_zero,add_zero]
  rfl

theorem d_mem (x : B.c.X i) (h : x ∈ P.part i) :
    B.c.d i x ∈ P.part (i+1) :=
  ⟨by rw [← P.left_d,h.1],by rw [← P.right_d,h.2]⟩

def c : Cochain.{u,v} k where
  X n := P.part n
  d n := ((B.c.d n).comp (P.part n).subtype).codRestrict (P.part (n+1))
    (fun x => P.d_mem x.val x.property)
  dd n x := Subtype.ext (B.c.dd n x.val)

theorem assoc (e : i+j=n) (d : n+r=s) (e' : j+r=l) (d' : i+l=s)
    (x : B.c.X i) (y : B.c.X j) (z : B.c.X r) :
    B.m d (B.m e x y) z = B.m d' x (B.m e' y z) := by
  subst l
  exact B.assoc e d x y z

theorem mul_mem (e : i+j=n) {x : B.c.X i} {y : B.c.X j} (hx : x ∈ P.part i) (hy : y ∈ P.part j) :
    B.m e x y ∈ P.part n := by
  change B.m _ P.e (B.m e x y) = _ ∧ B.m _ (B.m e x y) P.e = _
  constructor
  · rw [← assoc (zero_add i) e e (zero_add n), show B.m (zero_add i) P.e x = x from hx.1]
  · rw [assoc e (add_zero n) (add_zero j) e, show B.m (add_zero j) y P.e = y from hy.2]

def m (e : i+j=n) : P.c.X i →ₗ[k] P.c.X j →ₗ[k] P.c.X n where
  toFun x := ((B.m e x.val).comp (P.part j).subtype).codRestrict _ fun y =>
    P.mul_mem e x.property y.property
  map_add' x y := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (DFunLike.congr_fun ((B.m e).map_add x.val y.val) z.val)
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    exact Subtype.ext (DFunLike.congr_fun ((B.m e).map_smul a x.val) z.val)

def algebra : DiagonalDGA.Algebra.{u,v} k where
  c := P.c
  u := ⟨P.e,P.sq,P.sq⟩
  m := P.m
  du := Subtype.ext P.d
  unit x := ⟨Subtype.ext x.property.1,Subtype.ext x.property.2⟩
  assoc a d x y z := Subtype.ext (B.assoc a d x.val y.val z.val)
  leibniz := by
    intro i j n e x y
    apply Subtype.ext
    have h := B.leibniz e x.val y.val
    unfold twist at h ⊢
    split at h <;> rename_i t <;> first | rw [if_pos t]; exact h | rw [if_neg t]; exact h

#print axioms algebra
end Idem

end HigherReconstruction.Characteristic.Corner
