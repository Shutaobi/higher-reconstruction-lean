import HigherReconstruction.HHSharpMono

/-! # A faithful polynomial realization of the tensor algebra.

Multiplication by t has trivial kernel on the entire algebra, independently
of the grading. The inverse on a positive tensor power is division of the
unique coefficient by t; the ring itself need not contain 1/t.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open Polynomial

def ev : T k →ₐ[O k] Polynomial (K k) :=
  TensorAlgebra.lift (O k) ((LinearMap.mulRight (O k) X).comp
    (CAlgHom (R:=O k) (A:=K k)).toLinearMap)

theorem ev_letter (x : K k) : ev k (letter k x) = C x * X :=
  TensorAlgebra.lift_ι_apply _ x

theorem ev_base (b : O k) : ev k (base k b) = C (algebraMap (O k) (K k) b) :=
  ((ev k).commutes b).trans ((CAlgHom (R:=O k) (A:=K k)).commutes b).symm

theorem ev_mono (n : ℕ) (a : K k) : ev k (mono k n a) = C a * X ^ (n+1) := by
  rw [mono_apply,map_mul,map_pow,ev_letter,ev_letter,map_one,one_mul,mul_assoc,pow_succ']

theorem constant_ev (x : T k) : (ev k x).coeff 0 = algebraMap (O k) (K k) (π k x) := by
  refine induction k (P:=fun x => (ev k x).coeff 0 = algebraMap (O k) (K k) (π k x)) ?_ ?_ ?_ x
  · intro b; rw [ev_base,π_base,coeff_C_zero]
  · intro n a; rw [ev_mono,π_mono,map_zero,coeff_C_mul_X_pow,if_neg (by omega)]
  · intro a b ha hb; rw [map_add,coeff_add,map_add,map_add,ha,hb]

def readMono : ℕ → K k →ₗ[O k] T k
  | 0 => 0
  | n+1 => mono k n

def decode : (ℕ →₀ K k) →ₗ[O k] T k := Finsupp.lsum (O k) (readMono k)

theorem recover (x : T k) : base k (π k x) + decode k (ev k x).toFinsupp = x := by
  refine induction k (P:=fun x => base k (π k x) + decode k (ev k x).toFinsupp = x) ?_ ?_ ?_ x
  · intro b
    rw [ev_base,π_base,toFinsupp_C,decode,Finsupp.lsum_single,readMono,LinearMap.zero_apply,
      add_zero]
  · intro n a
    rw [ev_mono,π_mono,map_zero,toFinsupp_C_mul_X_pow,decode,Finsupp.lsum_single,readMono,
      zero_add]
  · intro a b ha hb
    rw [map_add,map_add,map_add,toFinsupp_add,map_add,add_add_add_comm,ha,hb]

theorem faithful : Function.Injective (ev k) := by
  intro x y h
  have e := base_inj k (((constant_ev k x).symm.trans
    (congrArg (fun q : Polynomial (K k) => q.coeff 0) h)).trans (constant_ev k y))
  exact (recover k x).symm.trans (by rw [e,h,recover])

theorem mono_injective (n : ℕ) : Function.Injective (mono k n) := by
  intro a b h
  have e := congrArg (ev k) h
  rw [ev_mono,ev_mono] at e
  have f := congrArg (fun q : Polynomial (K k) => q.coeff (n+1)) e
  simpa only [coeff_C_mul_X_pow,if_pos rfl] using f

theorem t_injective : Function.Injective (fun a : T k => base k (t k) * a) := by
  intro x y h
  have e := congrArg (ev k) h
  change ev k (base k (t k) * x) = ev k (base k (t k) * y) at e
  rw [map_mul,map_mul,ev_base] at e
  have nz : C (algebraMap (O k) (K k) (t k)) ≠ 0 :=
    (map_ne_zero_iff _ C_injective).mpr (base_t_ne k)
  exact faithful k (mul_left_cancel₀ nz e)

theorem divisible (x : T k) : ∃ y, base k (t k) * y = x - base k (π k x) := by
  refine induction k (P:=fun x => ∃ y, base k (t k) * y = x - base k (π k x)) ?_ ?_ ?_ x
  · intro b; exact ⟨0,by rw [π_base,sub_self,mul_zero]⟩
  · intro n a
    obtain ⟨b,hb⟩ := (t_bijective k).2 a
    exact ⟨mono k n b,by rw [π_mono,map_zero,sub_zero,base_mono,show t k • b = a from hb]⟩
  · rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [mul_add,hu,hv,map_add,map_add,sub_add_sub_comm]⟩

theorem t_kernel (x : T k) (z : residue k (π k x) = 0) : ∃ y, base k (t k) * y = x := by
  obtain ⟨r,hr⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (π k x) = 0 from z)
  obtain ⟨y,hy⟩ := divisible k x
  refine ⟨y+base k r,?_⟩
  rw [mul_add,hy,← map_mul,show π k x = t k * r from hr,sub_add_cancel]

end HigherReconstruction.HHSharp.Laurent
