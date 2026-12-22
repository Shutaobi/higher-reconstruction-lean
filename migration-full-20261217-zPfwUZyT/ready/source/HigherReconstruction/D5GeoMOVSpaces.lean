import HigherReconstruction.D5GeoDiagram
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
Peirce decomposition of an honest algebra bearing the marked vertices.
The ambient algebra is not presumed to be the direct sum of the quoted
number of copies of the ground field.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
namespace Moment
namespace MOV
universe u
variable {K P : Type u} [Field K] [Ring P] [Algebra K P] {b : Weyl.Vec K} (D : Diagram b P)

def out (R : Type u) [CommRing R] {T : Type u} [Ring T] [Algebra R T]
    (e : T) : Submodule R T where
  carrier := {x | e*x=x}
  zero_mem' := mul_zero _
  add_mem' hx hy := (mul_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r x hx := (mul_smul_comm r _ x).trans (congrArg (r • ·) hx)

def into (R : Type u) [CommRing R] {T : Type u} [Ring T] [Algebra R T]
    (e : T) : Submodule R T where
  carrier := {x | x*e=x}
  zero_mem' := zero_mul _
  add_mem' hx hy := (add_mul _ _ _).trans (congrArg₂ (· + ·) hx hy)
  smul_mem' r x hx := (smul_mul_assoc r x _).trans (congrArg (r • ·) hx)

def block (i j : V) : Submodule K P := out K (D.E i) ⊓ into K (D.E j)

theorem block_iff (i j : V) (x : P) :
    x ∈ block D i j ↔ D.E i*x=x ∧ x*D.E j=x := Iff.rfl

def row (i : V) := out K (D.E i)
def col (i : V) := into K (D.E i)

theorem hit_left {j : V} {x : P} (hx : x ∈ row D j) (i : V) :
    D.E i*x = if j=i then x else 0 := by
  have h : D.E j*x=x := hx
  calc
    D.E i*x = D.E i*D.E j*x := by rw [mul_assoc,h]
    _ = _ := by
      by_cases hi : i=j
      · subst j
        rw [D.idem,if_pos rfl,h]
      · rw [D.ortho,if_neg hi,zero_mul,if_neg (Ne.symm hi)]

theorem hit_right {j : V} {x : P} (hx : x ∈ col D j) (i : V) :
    x*D.E i = if j=i then x else 0 := by
  have h : x*D.E j=x := hx
  calc
    x*D.E i = x*(D.E j*D.E i) := by rw [← mul_assoc,h]
    _ = _ := by rw [D.ortho,mul_ite,mul_zero,h]

variable (one : ∑ i, D.E i = 1)

def rows (one : ∑ i, D.E i = 1) : P ≃ₗ[K] (∀ i, row D i) where
  toFun x i := ⟨D.E i*x,by change D.E i*(D.E i*x)=_; rw [← mul_assoc,D.idem]⟩
  invFun y := ∑ i, (y i).val
  left_inv x := by change ∑ i, D.E i*x = _; rw [← Finset.sum_mul,one,one_mul]
  right_inv y := by
    funext i
    apply Subtype.ext
    change D.E i * ∑ j, (y j).val = (y i).val
    rw [Finset.mul_sum]
    simp only [fun j => hit_left D (y j).property i,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  map_add' x y := funext fun i => Subtype.ext (mul_add (D.E i) x y)
  map_smul' c x := funext fun i => Subtype.ext (mul_smul_comm c (D.E i) x)

def blocks (one : ∑ j, D.E j = 1) (i : V) : row D i ≃ₗ[K] (∀ j, block D i j) where
  toFun x j := ⟨x.val*D.E j,by
    rw [block_iff]
    have h : D.E i*x.val=x.val := x.property
    exact ⟨by rw [← mul_assoc,h],by rw [mul_assoc,D.idem]⟩⟩
  invFun y := ⟨∑ j, (y j).val,(row D i).sum_mem (fun j _ => (y j).property.1)⟩
  left_inv x := by
    apply Subtype.ext
    change ∑ j, x.val*D.E j = _
    rw [← Finset.mul_sum,one,mul_one]
  right_inv y := by
    funext j
    apply Subtype.ext
    change (∑ k, (y k).val)*D.E j = (y j).val
    rw [Finset.sum_mul]
    simp only [fun k => hit_right D (y k).property.2 j,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  map_add' x y := funext fun j => Subtype.ext (add_mul x.val y.val (D.E j))
  map_smul' c x := funext fun j => Subtype.ext (smul_mul_assoc c x.val (D.E j))

def down (one : ∑ i, D.E i = 1) (j : V) : col D j ≃ₗ[K] (∀ i, block D i j) where
  toFun x i := ⟨D.E i*x.val,by
    rw [block_iff]
    have h : x.val*D.E j=x.val := x.property
    exact ⟨by rw [← mul_assoc,D.idem],by rw [mul_assoc,h]⟩⟩
  invFun y := ⟨∑ i, (y i).val,(col D j).sum_mem (fun i _ => (y i).property.2)⟩
  left_inv x := by
    apply Subtype.ext
    change ∑ i, D.E i*x.val = _
    rw [← Finset.sum_mul,one,one_mul]
  right_inv y := by
    funext i
    apply Subtype.ext
    change D.E i*(∑ k, (y k).val) = (y i).val
    rw [Finset.mul_sum]
    simp only [fun k => hit_left D (y k).property.1 i,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  map_add' x y := funext fun i => Subtype.ext (mul_add (D.E i) x.val y.val)
  map_smul' c x := funext fun i => Subtype.ext (mul_smul_comm c (D.E i) x.val)

def dim (i j : V) := Module.finrank K (block D i j)

include one
variable [Module.Finite K P]

theorem row_sum (i : V) : Module.finrank K (row D i) = ∑ j, dim D i j := by
  rw [(blocks D one i).finrank_eq,Module.finrank_pi_fintype]
  rfl

theorem col_sum (j : V) : Module.finrank K (col D j) = ∑ i, dim D i j := by
  rw [(down D one j).finrank_eq,Module.finrank_pi_fintype]
  rfl

theorem total : Module.finrank K P = ∑ i, ∑ j, dim D i j := by
  rw [(rows D one).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl (fun i _ => row_sum D one i)

end MOV
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
