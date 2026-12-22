import HigherReconstruction.HRFormsComm
import HigherReconstruction.HRFormsVertex
import Mathlib.Algebra.TrivSqZeroExt
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Derivative

/-! Identification of the one-simplex in the barycentric presentation
with k[t₀] ⊕ k[t₀] dt₀, including the differential and both faces.
As in Shift.DR.Simplicial.SetData.Arc, vertex 1 has t₀=0 and vertex 0 has t₀=1. -/
noncomputable section
namespace HigherReconstruction.HRForms.Line
open Polynomial TrivSqZeroExt
variable {k : Type} [Field k]
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

abbrev Pair (k : Type) [Field k] := TrivSqZeroExt (Polynomial k) (Polynomial k)
def t (k : Type) [Field k] : Forms k 1 := x k 0 false
def dt (k : Type) [Field k] : Forms k 1 := x k 0 true

def wire (k : Type) [Field k] (i : Fin 2) (b : Bool) : Pair k :=
  if b then inr (if i=0 then 1 else -1) else inl (if i=0 then X else 1-X)

theorem wire_ok (k : Type) [Field k] : Admissible (n:=1) (wire k) where
  tt _ _ := mul_comm _ _
  td _ _ := mul_comm _ _
  dd _ _ := by simp [wire]
  sumT := by
    rw [Fin.sum_univ_two,add_comm]
    simp [wire]
  sumD := by
    rw [Fin.sum_univ_two,add_comm]
    simp [wire]

def read (k : Type) [Field k] : Forms k 1 →ₐ[k] Pair k :=
  descend (wire k) (wire_ok k)

@[simp] theorem read_t (k : Type) [Field k] : read k (t k) = inl X := by
  simp [read,t,wire]

@[simp] theorem read_dt (k : Type) [Field k] : read k (dt k) = inr 1 := by
  simp [read,dt,wire]

def poly (k : Type) [Field k] : Polynomial k →ₐ[k] Forms k 1 := aeval (t k)

@[simp] theorem poly_X (k : Type) [Field k] : poly k X = t k := aeval_X _
@[simp] theorem poly_C (c : k) : poly k (C c) = algebraMap k (Forms k 1) c := aeval_C _ _

theorem poly_hom (p : Polynomial k) : Hom 0 (poly k p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [poly_C]; exact Hom.scalar a
  | add p q hp hq => rw [map_add]; exact Hom.plus hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,poly_X]
    exact Hom.times ih (Hom.time 0)

theorem dt_poly (p : Polynomial k) : dt k * poly k p = poly k p * dt k := by
  have hd : Hom 1 (dt k) := Hom.form 0
  simpa only [mul_zero,show OddRoof.DiscChart.Weight.χ k 0 = 1 by
    simp [OddRoof.DiscChart.Weight.χ],one_smul] using hd.comm (poly_hom p)

def differential (k : Type) [Field k] : Polynomial k →ₗ[k] Forms k 1 :=
  ((LinearMap.mul k (Forms k 1)).flip (dt k)).comp (poly k).toLinearMap

theorem differential_at (p : Polynomial k) : differential k p = poly k p * dt k := rfl

theorem read_poly (p : Polynomial k) : read k (poly k p) = inl p := by
  have e : (read k).comp (poly k) = inlAlgHom k (Polynomial k) (Polynomial k) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,poly_X,read_t]
    rfl
  exact DFunLike.congr_fun e p

theorem read_differential (p : Polynomial k) : read k (differential k p) = inr p := by
  rw [differential_at,map_mul,read_poly,read_dt,inl_mul_inr]
  simp

variable [CharZero k]

theorem dt_square (k : Type) [Field k] [CharZero k] : dt k * dt k = 0 :=
  (show Hom 1 (dt k) from Hom.form 0).odd_square (by decide)

def write (k : Type) [Field k] [CharZero k] : Pair k →ₐ[k] Forms k 1 :=
  TrivSqZeroExt.lift (poly k) (differential k)
    (by
      intro p q
      rw [differential_at,differential_at,mul_assoc,← mul_assoc (dt k),dt_poly,
        mul_assoc (poly k q),dt_square,mul_zero,mul_zero])
    (by
      intro p q
      change differential k (p*q) = _
      rw [differential_at,differential_at,map_mul,mul_assoc])
    (by
      intro p q
      change differential k (q*p) = _
      rw [differential_at,differential_at,map_mul,mul_assoc,mul_assoc,dt_poly])

theorem write_inl (p : Polynomial k) : write k (inl p) = poly k p := by
  rw [write,TrivSqZeroExt.lift_apply_inl]

theorem write_inr (p : Polynomial k) : write k (inr p) = differential k p := by
  rw [write,TrivSqZeroExt.lift_apply_inr]

theorem write_read (k : Type) [Field k] [CharZero k] :
    (write k).comp (read k) = AlgHom.id k (Forms k 1) := by
  have ht : x k 1 false = (1 : Forms k 1) - t k := by
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    exact (Fin.sum_univ_two (fun i : Fin 2 => x k (n:=1) i false)).symm.trans (sumT k 1)
  have hd : x k 1 true = -(dt k) := by
    apply eq_neg_iff_add_eq_zero.mpr
    rw [add_comm]
    exact (Fin.sum_univ_two (fun i : Fin 2 => x k (n:=1) i true)).symm.trans (sumD k 1)
  apply alg_ext
  intro i b
  fin_cases i <;> cases b
  · change write k (read k (t k)) = t k
    rw [read_t,write_inl,poly_X]
  · change write k (read k (dt k)) = dt k
    rw [read_dt,write_inr,differential_at,map_one,one_mul]
  · change write k (read k (x k (n:=1) 1 false)) = x k (n:=1) 1 false
    rw [ht,map_sub,map_one,map_sub,map_one,read_t,write_inl,poly_X]
  · change write k (read k (x k (n:=1) 1 true)) = x k (n:=1) 1 true
    rw [hd,map_neg,map_neg,read_dt,write_inr,differential_at,map_one,one_mul]

theorem read_write (k : Type) [Field k] [CharZero k] :
    (read k).comp (write k) = AlgHom.id k (Pair k) := by
  apply AlgHom.ext
  intro p
  rw [← inl_fst_add_inr_snd_eq p,AlgHom.comp_apply,map_add,write_inl,write_inr,
    map_add,read_poly,read_differential]
  rfl

def equiv (k : Type) [Field k] [CharZero k] : Forms k 1 ≃ₐ[k] Pair k :=
  AlgEquiv.ofAlgHom (read k) (write k) (read_write k) (write_read k)

omit [CharZero k] in
theorem d_poly (p : Polynomial k) : d k 1 (poly k p) = differential k (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [poly_C,d_c,derivative_C,map_zero]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | monomial n a ih =>
    have ht : dt k * t k = t k * dt k := by
      simpa only [poly_X] using dt_poly (X : Polynomial k)
    have hd : d k 1 (t k) = dt k := by simp [t,dt]
    rw [pow_succ,← mul_assoc,map_mul,poly_X,differential_step (poly_hom _),ih,
      show OddRoof.DiscChart.Weight.χ k 0 = 1 by simp [OddRoof.DiscChart.Weight.χ],
      one_smul,derivative_mul (f:=C a * X^n) (g:=X),derivative_X,mul_one,map_add,
      differential_at,differential_at,differential_at,
      map_mul (poly k) (derivative (C a * X^n)) X,poly_X,mul_assoc,ht,← mul_assoc,hd]

theorem d_differential (p : Polynomial k) : d k 1 (differential k p) = 0 := by
  rw [differential_at,d_mul,d_poly,differential_at,mul_assoc,dt_square,mul_zero]
  simp [dt]

theorem read_derivative (a : Forms k 1) :
    equiv k (d k 1 a) = inr (derivative (equiv k a).fst) := by
  have e : a = poly k (read k a).fst + differential k (read k a).snd := by
    rw [← write_inl,← write_inr,← map_add,inl_fst_add_inr_snd_eq]
    exact (DFunLike.congr_fun (write_read k) a).symm
  change read k (d k 1 a) = inr (derivative (read k a).fst)
  conv_lhs => rw [e]
  rw [map_add,d_poly,d_differential,add_zero,read_differential]

theorem face (u : Fin 2) (a : Forms k 1) :
    atVertex k u a = Polynomial.eval (if u=0 then (1:k) else 0) (equiv k a).fst := by
  have ep : (atVertex k u).comp (poly k) = aeval (if u=0 then (1:k) else 0) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,poly_X,aeval_X,t,vertex_x]
    rfl
  have e : a = poly k (read k a).fst + differential k (read k a).snd := by
    rw [← write_inl,← write_inr,← map_add,inl_fst_add_inr_snd_eq]
    exact (DFunLike.congr_fun (write_read k) a).symm
  conv_lhs => rw [e]
  rw [map_add,differential_at,map_mul,dt,vertex_x,show vertexValues k u 0 true = 0 by rfl,
    mul_zero,add_zero,← AlgHom.comp_apply,ep,Polynomial.coe_aeval_eq_eval]
  rfl

#print axioms write_read
#print axioms read_write
#print axioms equiv
#print axioms read_derivative
#print axioms face
end HigherReconstruction.HRForms.Line
end
