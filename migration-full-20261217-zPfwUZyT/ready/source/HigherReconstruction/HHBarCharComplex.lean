import HigherReconstruction.HHBarCharEmpty
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# §2.3: the full bracket complex

Uncurved A∞ data are a degree-one square-zero coderivation of the
tensor coalgebra, annihilating the empty tensor. The commutator with it
is the differential. No arity truncation or bound on the algebra is used.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}

variable {D E F : Op k A}

structure AlgebraBar (k : Type*) [Field k] (g : A → ℤ) where
  b : Op k A
  form : Form g 1 b
  uncurved : b 1 = 0
  square : b.comp b = 0

theorem comm_flip (p q : ℤ) (D E : Op k A) :
    comm p q D E = -(koszulSign k (p*q) • comm q p E D) := by
  rw [comm,comm,mul_comm q p,smul_sub,smul_smul,sign_square,one_smul]
  abel

theorem comm_sub_left (p q : ℤ) (D E F : Op k A) :
    comm p q (D-E) F = comm p q D F - comm p q E F := by
  rw [comm,comm,comm,LinearMap.sub_comp,LinearMap.comp_sub,smul_sub]; abel

theorem comm_sub_right (p q : ℤ) (D E F : Op k A) :
    comm p q D (E-F) = comm p q D E - comm p q D F := by
  rw [comm,comm,comm,LinearMap.sub_comp,LinearMap.comp_sub,smul_sub]; abel

namespace AlgebraBar

variable (B : AlgebraBar k g)

def diff (p : ℤ) : Op k A →ₗ[k] Op k A where
  toFun D := B.b.comp D - koszulSign k p • D.comp B.b
  map_add' D E := by rw [LinearMap.comp_add,LinearMap.add_comp,smul_add]; abel
  map_smul' c D := by
    rw [LinearMap.comp_smul,LinearMap.smul_comp,smul_comm (koszulSign k p) c]
    exact (smul_sub c _ _).symm

theorem diff_eq (p : ℤ) (D : Op k A) :
    B.diff p D = B.b.comp D - koszulSign k p • D.comp B.b := rfl

theorem diff_form (h : Form g p D) : Form g (p+1) (B.diff p D) := by
  have f := B.form.comm h
  rw [comm,one_mul,add_comm] at f
  exact f

theorem diff_empty (p : ℤ) (D : Op k A) : B.diff p D 1 = B.b (D 1) := by
  rw [diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    B.uncurved,map_zero,smul_zero,sub_zero]

theorem op_neg_smul (a : k) (D : Op k A) : (-a) • D = -(a • D) := neg_smul a D

theorem diff_square (p : ℤ) (D : Op k A) : B.diff (p+1) (B.diff p D) = 0 := by
  rw [diff_eq,diff_eq,← neg_sign,LinearMap.comp_sub,LinearMap.sub_comp,
    ← LinearMap.comp_assoc,B.square,LinearMap.zero_comp,LinearMap.comp_smul,LinearMap.smul_comp,
    LinearMap.comp_assoc,LinearMap.comp_assoc,B.square,LinearMap.comp_zero,
    smul_zero,sub_zero,zero_sub,op_neg_smul,sub_self]

theorem diff_comp (p q : ℤ) (D E : Op k A) : B.diff (p+q) (D.comp E) =
    (B.diff p D).comp E + koszulSign k p • (D.comp (B.diff q E)) := by
  simp only [diff_eq,LinearMap.sub_comp,LinearMap.comp_sub,LinearMap.smul_comp,
    LinearMap.comp_smul,LinearMap.comp_assoc,koszulSign_add,smul_sub,smul_smul]
  abel

theorem diff_comm (p q : ℤ) (D E : Op k A) : B.diff (p+q) (comm p q D E) =
    comm (p+1) q (B.diff p D) E + koszulSign k p • comm p (q+1) D (B.diff q E) := by
  have e : koszulSign k p * koszulSign k (p*(q+1)) = koszulSign k (p*q) := by
    rw [mul_add,mul_one,koszulSign_add,mul_left_comm,sign_square,mul_one]
  rw [comm,comm,comm,map_sub,map_smul,diff_comp,add_comm p q,diff_comp,smul_sub,smul_smul,e,
    add_mul,one_mul,koszulSign_add,smul_add,smul_smul]
  abel

def cycles (p : ℤ) : Submodule k (Op k A) := forms k g p ⊓ LinearMap.ker (B.diff p)

def boundaries (p : ℤ) : Submodule k (B.cycles p) :=
  ((forms k g (p-1)).map (B.diff (p-1))).comap (B.cycles p).subtype

abbrev modBound {T : Type*} [AddCommGroup T] [Module k T] (V : Submodule k T) := T ⧸ V

/-- Suspended index p, i.e. the ordinary Hochschild degree is p+1. -/
abbrev HH (p : ℤ) := modBound (k:=k) (T:=B.cycles p) (B.boundaries p)

theorem exact_iff {p : ℤ} (x : B.cycles p) :
    (B.boundaries p).mkQ x = 0 ↔ ∃ D : Op k A, Form g (p-1) D ∧ B.diff (p-1) D = x.val := by
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]; rfl

theorem boundary_mem {p : ℤ} (h : Form g (p-1) D) : B.diff (p-1) D ∈ B.cycles p := by
  have a := B.diff_form h
  have z := B.diff_square (p-1) D
  rw [sub_add_cancel] at a z
  exact ⟨a,z⟩

theorem bracket_mem {p q : ℤ} (x : B.cycles p) (y : B.cycles q) :
    comm p q x.val y.val ∈ B.cycles (p+q) := by
  have hx : Form g p x.val := x.property.1
  have hy : Form g q y.val := y.property.1
  refine ⟨hx.comm hy,?_⟩
  change B.diff (p+q) _ = 0
  have dx : B.diff p x.val = 0 := x.property.2
  have dy : B.diff q y.val = 0 := y.property.2
  rw [diff_comm,dx,dy]
  simp [comm]

#print axioms diff_square
#print axioms diff_comm
#print axioms bracket_mem
end AlgebraBar
end HigherReconstruction.Characteristic
