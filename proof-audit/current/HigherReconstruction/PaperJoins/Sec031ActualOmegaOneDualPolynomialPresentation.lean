import HigherReconstruction.HRFormsTag
import HigherReconstruction.HRFormsComm
import Mathlib.Algebra.TrivSqZeroExt

/-! The actual barycentric polynomial-form algebra on Δ¹. The coordinate
is the original t₀, so vertex 1 has t₀=0 and vertex 0 has t₀=1.
This is not a replacement simplicial model: the inverse is evaluated
in the very RingQuot used by HRForms. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.HRForms
open Finset
variable (k : Type) [Field k] [CharZero k]

abbrev IntervalDual31 := TrivSqZeroExt (Polynomial k) (Polynomial k)
def intervalT31 : Forms k 1 := x k 0 false
def intervalDt31 : Forms k 1 := x k 0 true

omit [CharZero k] in
theorem intervalT_one31 : x k (1:Fin 2) false = 1 - intervalT31 k := by
  apply eq_sub_iff_add_eq.mpr
  have h := sumT k 1
  rw [Fin.sum_univ_two] at h
  simpa [intervalT31,add_comm] using h

omit [CharZero k] in
theorem intervalDt_one31 : x k (1:Fin 2) true = -(intervalDt31 k) := by
  apply eq_neg_of_add_eq_zero_left
  have h := sumD k 1
  rw [Fin.sum_univ_two] at h
  simpa [intervalDt31,add_comm] using h

theorem intervalDt_sq31 : intervalDt31 k * intervalDt31 k = 0 :=
  (Hom.form (k:=k) (n:=1) (0:Fin 2)).odd_square (by decide)

def intervalPoly31 : Polynomial k →ₐ[k] Forms k 1 :=
  Polynomial.aeval (intervalT31 k)

omit [CharZero k] in
theorem intervalPoly_hom31 (p : Polynomial k) : Hom 0 (intervalPoly31 k p) := by
  have ht (n : ℕ) : Hom 0 ((intervalT31 k)^n) := by
    induction n with
    | zero => simpa using (Hom.scalar (n:=1) (1:k))
    | succ n ih =>
      rw [pow_succ]
      exact Hom.times ih (Hom.time (0:Fin 2))
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact Hom.plus hp hq
  | monomial n a =>
    rw [intervalPoly31,Polynomial.aeval_monomial]
    simpa only [zero_add] using Hom.times (Hom.scalar (n:=1) a) (ht n)

omit [CharZero k] in
theorem intervalDt_comm31 (p : Polynomial k) :
    intervalDt31 k * intervalPoly31 k p = intervalPoly31 k p * intervalDt31 k := by
  have hc := (Hom.form (k:=k) (n:=1) (0:Fin 2)).comm (intervalPoly_hom31 k p)
  simpa [intervalDt31,OddRoof.DiscChart.Weight.χ] using hc

def intervalValues31 (i : Fin 2) (b : Bool) : IntervalDual31 k :=
  if b then TrivSqZeroExt.inr (if i=0 then 1 else -1)
  else TrivSqZeroExt.inl (if i=0 then Polynomial.X else 1-Polynomial.X)

def intervalRead31 : Forms k 1 →ₐ[k] IntervalDual31 k :=
  descend (intervalValues31 k) {
    tt _ _ := mul_comm _ _
    td _ _ := mul_comm _ _
    dd i j := by simp [intervalValues31,TrivSqZeroExt.inr_mul_inr]
    sumT := by
      apply TrivSqZeroExt.ext <;> simp [Fin.sum_univ_two,intervalValues31]
    sumD := by
      apply TrivSqZeroExt.ext <;> simp [Fin.sum_univ_two,intervalValues31]
  }

omit [CharZero k] in
theorem intervalRead_x31 (i : Fin 2) (b : Bool) :
    intervalRead31 k (x k i b) = intervalValues31 k i b :=
  descend_x _ _ _ _

omit [CharZero k] in
theorem intervalRead_poly31 (p : Polynomial k) :
    intervalRead31 k (intervalPoly31 k p) = TrivSqZeroExt.inl p := by
  have h : (intervalRead31 k).comp (intervalPoly31 k) =
    TrivSqZeroExt.inlAlgHom k (Polynomial k) (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [intervalPoly31,intervalT31,intervalRead_x31,intervalValues31]
  exact DFunLike.congr_fun h p

omit [CharZero k] in
theorem intervalRead_odd31 (p : Polynomial k) :
    intervalRead31 k (intervalPoly31 k p * intervalDt31 k) = TrivSqZeroExt.inr p := by
  rw [map_mul,intervalRead_poly31,intervalDt31,intervalRead_x31]
  simp [intervalValues31,TrivSqZeroExt.inl_mul_inr,smul_eq_mul]

private theorem interval_form_mul31 (p q r s : Polynomial k) :
    (intervalPoly31 k p + intervalPoly31 k q * intervalDt31 k) *
      (intervalPoly31 k r + intervalPoly31 k s * intervalDt31 k) =
    intervalPoly31 k (p*r) + intervalPoly31 k (p*s+q*r) * intervalDt31 k := by
  let f := intervalPoly31 k
  let dt := intervalDt31 k
  have hqr : (f q * dt) * f r = (f q * f r) * dt := by
    rw [mul_assoc,intervalDt_comm31,mul_assoc]
  have hqs : (f q * dt) * (f s * dt) = 0 := by
    calc
      (f q * dt) * (f s * dt) = f q * ((dt * f s) * dt) := by simp only [mul_assoc]
      _ = f q * ((f s * dt) * dt) := by rw [intervalDt_comm31]
      _ = 0 := by rw [mul_assoc (f s) dt dt,intervalDt_sq31,mul_zero,mul_zero]
  simp only [map_mul,map_add,add_mul,mul_add]
  rw [hqr,hqs,add_zero,← mul_assoc (f p) (f s) dt]
  dsimp only [f,dt]
  let a : Forms k 1 := intervalPoly31 k p * intervalPoly31 k s * intervalDt31 k
  let b : Forms k 1 := intervalPoly31 k p * intervalPoly31 k r
  let c : Forms k 1 := intervalPoly31 k q * intervalPoly31 k r * intervalDt31 k
  change b + c + a = b + (a+c)
  calc
    b + c + a = b + (c+a) := add_assoc b c a
    _ = b + (a+c) := congrArg (fun z : Forms k 1 => b+z) (add_comm c a)

theorem intervalNormal31 (z : Forms k 1) :
    ∃ p q : Polynomial k, z = intervalPoly31 k p + intervalPoly31 k q * intervalDt31 k := by
  refine generate (P:=fun w : Forms k 1 => ∃ p q : Polynomial k,
    w = intervalPoly31 k p + intervalPoly31 k q * intervalDt31 k) ?_ ?_ ?_ ?_ z
  · intro c
    refine ⟨Polynomial.C c,0,?_⟩
    simp [intervalPoly31]
  · intro i b
    fin_cases i <;> cases b
    · exact ⟨Polynomial.X,0,by simp [intervalPoly31,intervalT31]⟩
    · exact ⟨0,1,by simp [intervalDt31]⟩
    · refine ⟨1-Polynomial.X,0,?_⟩
      change x k (1:Fin 2) false = _
      rw [intervalT_one31]
      simp [intervalPoly31]
    · refine ⟨0,-1,?_⟩
      change x k (1:Fin 2) true = _
      rw [intervalDt_one31]
      simp only [map_zero,zero_add,map_neg,map_one]
      change -intervalDt31 k = (-(1:Forms k 1)) * intervalDt31 k
      calc
        -intervalDt31 k = -((1:Forms k 1) * intervalDt31 k) :=
          congrArg (fun z : Forms k 1 => -z) (one_mul (intervalDt31 k)).symm
        _ = (-(1:Forms k 1)) * intervalDt31 k := (neg_mul (1:Forms k 1) (intervalDt31 k)).symm
  · rintro a b ⟨p,q,rfl⟩ ⟨r,s,rfl⟩
    exact ⟨p*r,p*s+q*r,interval_form_mul31 k p q r s⟩
  · rintro a b ⟨p,q,rfl⟩ ⟨r,s,rfl⟩
    refine ⟨p+r,q+s,?_⟩
    simp only [map_add,add_mul]
    ac_rfl

theorem intervalRead_bijective31 : Function.Bijective (intervalRead31 k) := by
  constructor
  · intro a b h
    obtain ⟨p,q,rfl⟩ := intervalNormal31 k a
    obtain ⟨r,s,rfl⟩ := intervalNormal31 k b
    simp only [map_add,intervalRead_poly31,intervalRead_odd31] at h
    have hp := congrArg TrivSqZeroExt.fst h
    have hq := congrArg TrivSqZeroExt.snd h
    simp only [TrivSqZeroExt.fst_add,TrivSqZeroExt.fst_inl,TrivSqZeroExt.fst_inr,add_zero] at hp
    simp only [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_inl,TrivSqZeroExt.snd_inr,zero_add] at hq
    rw [hp,hq]
  · intro z
    refine ⟨intervalPoly31 k z.fst + intervalPoly31 k z.snd * intervalDt31 k,?_⟩
    rw [map_add,intervalRead_poly31,intervalRead_odd31]
    exact TrivSqZeroExt.inl_fst_add_inr_snd_eq z

def intervalFormsEquiv31 : Forms k 1 ≃ₐ[k] IntervalDual31 k :=
  AlgEquiv.ofBijective (intervalRead31 k) (intervalRead_bijective31 k)

#print axioms intervalDt_sq31
#print axioms intervalRead_bijective31
#print axioms intervalFormsEquiv31
end HigherReconstruction.HRForms
end
