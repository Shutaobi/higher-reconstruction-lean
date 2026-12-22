import HigherReconstruction.D5Family
import Mathlib.Algebra.Polynomial.Derivative

/-!
# δ is literally the parameter derivative of the original H_c

This is independent of the weight estimate: the parameter is a polynomial
variable over the full formal power-series ring. No truncation is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal

open MvPowerSeries (C X)
open V

variable {K : Type*} [Field K]
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
local notation "𝒞" => Polynomial.C
local notation "τ" => (Polynomial.X : Polynomial (S K))

/-- The actual root, as a polynomial in an independent parameter. -/
def rootPoly (p : Dual) : Polynomial (S K) :=
  𝒞 (rs 1 p.1) + τ * 𝒞 (rs 4 p.2)

theorem rootPoly_eval (p : Dual) (c : K) : (rootPoly p).eval (C c) = approxAt c 1 p := by
  rcases p with ⟨a,b⟩
  rw [rootPoly, Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Polynomial.eval_C]
  simp only [approxAt,epsilon,rs,map_mul,pow_one]
  rw [pow_succ _ 3,map_mul]
  ring

def elemPoly : List (Polynomial (S K)) → List (Polynomial (S K))
  | [] => [1]
  | b :: bs =>
    let p := elemPoly bs
    List.zipWith (· + ·) (p ++ [0]) (0 :: p.map (b*b*·))

theorem eval_elemPoly (c : K) (l : List (Polynomial (S K))) :
    (elemPoly l).map (fun p => p.eval (C c)) =
      elemS (l.map (fun p => p.eval (C c))) := by
  let f : Polynomial (S K) →+* S K := Polynomial.evalRingHom (C c)
  change (elemPoly l).map f = elemS (l.map f)
  induction l with
  | nil => simp [elemPoly,elemS]
  | cons p l ih =>
    simp only [elemPoly,elemS,List.map_cons,List.map_zipWith,map_add]
    have hh :
        List.zipWith (fun i j => f i + f j) (elemPoly l ++ [0])
          (0 :: List.map (fun x => p*p*x) (elemPoly l)) =
        List.zipWith (·+·) ((elemPoly l ++ [0]).map f)
          ((0 :: List.map (fun x => p*p*x) (elemPoly l)).map f) := by
      rw [List.zipWith_map]
    rw [hh]
    simp only [List.map_append,List.map_cons,List.map_nil,map_zero,List.map_map]
    have hl :
        List.map (⇑f ∘ fun x => p*p*x) (elemPoly l) =
          List.map (fun x => f p * f p * x) ((elemPoly l).map f) := by
      rw [List.map_map]
      exact List.map_congr_left (by intro x _; simp)
    rw [hl,ih]

def Ppoly : Polynomial (S K) :=
  (cartan.map rootPoly).prod

def Epoly (j : ℕ) : Polynomial (S K) :=
  readEntry 0 (elemPoly (cartan.map rootPoly)) j

def Hpoly : Polynomial (S K) :=
  𝒞 (𝕏^2+𝕐*ℤz^2) + 𝒞 (C (2:K)*ℤz) * Ppoly +
    Epoly 0 * 𝒞 (𝕐^4) - Epoly 1 * 𝒞 (𝕐^3) + Epoly 2 * 𝒞 (𝕐^2) -
    Epoly 3 * 𝒞 𝕐 + Epoly 4

theorem eval_Ppoly (c : K) : (Ppoly : Polynomial (S K)).eval (C c) = P_c c := by
  change (Polynomial.evalRingHom (C c)) (List.map rootPoly cartan).prod = _
  simp only [P_c, roots, map_list_prod,List.map_map]
  congr 1
  exact List.map_congr_left (fun a _ => rootPoly_eval a c)

theorem eval_Epoly (c : K) (j : ℕ) : (Epoly j : Polynomial (S K)).eval (C c) = E_c c j := by
  change (Polynomial.evalRingHom (C c)) (readEntry 0 (elemPoly (cartan.map rootPoly)) j) = _
  simp only [E_c]
  rw [← readEntry_map (Polynomial.evalRingHom (C c)), map_zero]
  change readEntry 0 ((elemPoly (cartan.map rootPoly)).map (fun p => p.eval (C c))) j = _
  rw [eval_elemPoly,List.map_map]
  have h : List.map ((fun p => Polynomial.eval (C c) p) ∘ rootPoly) cartan = roots c :=
    List.map_congr_left (fun a _ => rootPoly_eval a c)
  rw [h]

theorem Hpoly_eval (c : K) : (Hpoly : Polynomial (S K)).eval (C c) = H_c c := by
  simp only [Hpoly,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,
    eval_Ppoly,eval_Epoly,H_c,G_c]
  ring


theorem polynomial_mul_coeff_one (f g : Polynomial (S K)) :
    (f*g).coeff 1 = f.coeff 0 * g.coeff 1 + f.coeff 1 * g.coeff 0 := by
  have h : Finset.antidiagonal (1 : ℕ) = {(0,1),(1,0)} := by decide +kernel
  rw [Polynomial.coeff_mul,h,Finset.sum_insert (by simp),Finset.sum_singleton]

/-- The dth homogeneous Cartan expression has denominator Nᵈ;
its coefficient of the original parameter has denominator Nᵈ⁺³. -/
structure PairCoeff (d : ℕ) (p : Dual) (f : Polynomial (S K)) : Prop where
  const : f.coeff 0 = rs d p.1
  first : f.coeff 1 = rs (d+3) p.2

namespace PairCoeff

theorem add {d : ℕ} {p q : Dual} {f g : Polynomial (S K)}
    (hp : PairCoeff d p f) (hq : PairCoeff d q g) :
    PairCoeff d (dAdd p q) (f+g) where
  const := by rw [Polynomial.coeff_add,hp.const,hq.const]; exact (rs_add _ _ _).symm
  first := by rw [Polynomial.coeff_add,hp.first,hq.first]; exact (rs_add _ _ _).symm

theorem mul {d e : ℕ} {p q : Dual} {f g : Polynomial (S K)}
    (hp : PairCoeff d p f) (hq : PairCoeff e q g) :
    PairCoeff (d+e) (dMul p q) (f*g) where
  const := by rw [Polynomial.mul_coeff_zero,hp.const,hq.const]; exact (rs_mul d e _ _).symm
  first := by
    rw [polynomial_mul_coeff_one,hp.const,hq.first,hp.first,hq.const]
    change _ = rs (d+e+3) (rowAdd (rowMul p.2 q.1) (rowMul p.1 q.2))
    rw [rs_add]
    have h1 : (rs (d+e+3) (rowMul p.2 q.1) : S K) = rs (d+3) p.2*rs e q.1 := by
      rw [show d+e+3 = (d+3)+e by omega,rs_mul]
    have h2 : (rs (d+e+3) (rowMul p.1 q.2) : S K) = rs d p.1*rs (e+3) q.2 := by
      rw [show d+e+3 = d+(e+3) by omega,rs_mul]
    rw [h1,h2,add_comm]

theorem zero (d : ℕ) : PairCoeff d Approx.dq (0 : Polynomial (S K)) := by
  constructor <;> simp [Approx.dq,rs_nil]

theorem one : PairCoeff 0 dOne (1 : Polynomial (S K)) := by
  constructor <;> simp [dOne,rs,rowS,Polynomial.coeff_one]

theorem mul_dq {d : ℕ} {p : Dual} {f : Polynomial (S K)} :
    PairCoeff d (dMul p Approx.dq) f → PairCoeff d Approx.dq f := by
  intro h; constructor
  · simpa [dMul,Approx.dq,rs,rowS,rowS_mul] using h.const
  · simpa [dMul,Approx.dq,rs,rowS,rowS_mul,rowS_add] using h.first

theorem root (p : Dual) : PairCoeff 1 p (rootPoly p : Polynomial (S K)) := by
  constructor
  · simp [rootPoly]
  · simp [rootPoly]

end PairCoeff

theorem elem_pair (l : List Dual) (j : ℕ) :
    PairCoeff (2*j) (readEntry Approx.dq (elem l) j)
      (readEntry 0 (elemPoly (l.map rootPoly)) j : Polynomial (S K)) := by
  induction l generalizing j with
  | nil => cases j <;> first | exact PairCoeff.one | exact PairCoeff.zero _
  | cons p l ih =>
    let a : Polynomial (S K) := rootPoly p
    let d := dMul p p
    have hz : PairCoeff 2 d (a*a) := (PairCoeff.root p).mul (PairCoeff.root p)
    let lD := elem l
    let lS := elemPoly (l.map (rootPoly (K := K)))
    have hD :
        readEntry Approx.dq (elem (p::l)) j =
          dAdd (readEntry Approx.dq lD j) (readEntry Approx.dq (Approx.dq :: lD.map (dMul d)) j) := by
      rw [show elem (p::l) = List.zipWith dAdd (lD ++ [Approx.dq])
        (Approx.dq :: lD.map (dMul d)) from rfl]
      simpa only [show dAdd Approx.dq Approx.dq = Approx.dq from rfl,readEntry_append]
        using readEntry_zip dAdd Approx.dq Approx.dq j (lD ++ [Approx.dq])
          (Approx.dq :: lD.map (dMul d)) (by simp)
    have hS :
        readEntry 0 (elemPoly ((p::l).map (rootPoly (K := K)))) j =
          readEntry 0 lS j + readEntry 0 (0 :: lS.map ((a*a)*·)) j := by
      rw [show elemPoly ((p::l).map rootPoly) = List.zipWith (·+·) (lS ++ [0])
        (0 :: lS.map ((a*a)*·)) from rfl]
      have hv := readEntry_zip (·+·) (0 : Polynomial (S K)) (0 : Polynomial (S K)) j (lS ++ [0])
          (0 :: lS.map ((a*a)*·)) (by simp)
      simp only [zero_add] at hv
      rw [readEntry_append (0 : Polynomial (S K)) lS j] at hv
      exact hv
    rw [hD,hS]
    apply PairCoeff.add (ih j)
    cases j with
    | zero => exact PairCoeff.zero 0
    | succ j =>
      have hS' : readEntry 0 (0 :: lS.map ((a*a)*·)) (j+1) =
          a*a * readEntry 0 lS j := by
        change readEntry 0 (lS.map ((a*a)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((a*a)*·) 0 lS j
      rw [hS',Nat.mul_succ,add_comm (2*j)]
      have hh : PairCoeff (2+2*j) (dMul d (readEntry Approx.dq lD j))
             (a*a * readEntry 0 lS j) := hz.mul (ih j)
      change PairCoeff (2+2*j) (readEntry Approx.dq (lD.map (dMul d)) j) _
      simp only [readEntry,List.getElem?_map] at hh ⊢
      cases hj : lD[j]? with
      | some q => simpa [hj] using hh
      | none => exact PairCoeff.mul_dq (by simpa [hj] using hh)

theorem prod_pair (l : List Dual) :
    PairCoeff l.length (l.foldr dMul dOne) ((l.map rootPoly).prod : Polynomial (S K)) := by
  induction l with
  | nil => exact PairCoeff.one
  | cons a l ih =>
    simp only [List.length_cons,List.foldr_cons,List.map_cons,List.prod_cons]
    rw [add_comm l.length 1]
    exact (PairCoeff.root a).mul ih

theorem Ppoly_pair : PairCoeff 5 P_dual (Ppoly : Polynomial (S K)) :=
  prod_pair cartan

theorem Epoly_pair (j : ℕ) : PairCoeff (2*j) (E_dual j) (Epoly j : Polynomial (S K)) :=
  elem_pair cartan j

theorem rs_shift (d : ℕ) (p : Row) : (rs (d+3) p : S K) = C ((N : K)⁻¹ ^ 3)*rs d p := by
  rw [add_comm d 3]
  simp only [rs,pow_add,map_mul,mul_assoc]

section CharZero
variable [CharZero K]

theorem Hpoly_coeff0 : (Hpoly : Polynomial (S K)).coeff 0 = H := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← map_zero (C (σ := V) (R := K)), Hpoly_eval, H_c_zero]

theorem Hpoly_coeff1 : (Hpoly : Polynomial (S K)).coeff 1 = δ := by
  simp only [Hpoly,Polynomial.coeff_add,Polynomial.coeff_sub,Polynomial.coeff_C_mul,Polynomial.coeff_mul_C,
    Polynomial.coeff_C_succ,Ppoly_pair.first,(Epoly_pair 0).first,(Epoly_pair 1).first,(Epoly_pair 2).first,
    (Epoly_pair 3).first,(Epoly_pair 4).first,zero_add]
  change C (2:K)*ℤz*rs 8 (P_dual.2) +
    rs 3 (E_dual 0).2 * 𝕐^4 - rs 5 (E_dual 1).2 * 𝕐^3 +
    rs 7 (E_dual 2).2 * 𝕐^2 - rs 9 (E_dual 3).2 * 𝕐 +
    rs 11 (E_dual 4).2 = _
  rw [rs_shift 5 P_dual.2,rs_shift 0 (E_dual 0).2,rs_shift 2 (E_dual 1).2,
    rs_shift 4 (E_dual 2).2,rs_shift 6 (E_dual 3).2,rs_shift 8 (E_dual 4).2,delta_shape,shape]
  ring

theorem Hpoly_derivative_zero : (Hpoly : Polynomial (S K)).derivative.eval 0 = δ := by
  rw [← Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_derivative]
  simpa using Hpoly_coeff1 (K := K)

end CharZero

/-- Parameter degree r has a gain of 5r in the underlying weighted filtration. -/
def HasWeights (d : ℕ) (p : Polynomial (S K)) : Prop :=
  ∀ r : ℕ, p.coeff r ∈ W (d+5*r)

namespace HasWeights

theorem zero (d : ℕ) : HasWeights d (0 : Polynomial (S K)) := by
  intro r; simp

theorem add {d : ℕ} {p q : Polynomial (S K)} (hp : HasWeights d p) (hq : HasWeights d q) :
    HasWeights d (p+q) := by
  intro r; rw [Polynomial.coeff_add]
  exact Ideal.add_mem _ (hp r) (hq r)

theorem sub {d : ℕ} {p q : Polynomial (S K)} (hp : HasWeights d p) (hq : HasWeights d q) :
    HasWeights d (p-q) := by
  intro r; rw [Polynomial.coeff_sub]
  exact Ideal.sub_mem _ (hp r) (hq r)

theorem mul {d e : ℕ} {p q : Polynomial (S K)} (hp : HasWeights d p) (hq : HasWeights e q) :
    HasWeights (d+e) (p*q) := by
  intro r; rw [Polynomial.coeff_mul]
  apply Submodule.sum_mem
  rintro ⟨i,j⟩ hij
  have h : i+j=r := Finset.mem_antidiagonal.mp hij
  exact W_anti (by omega : d+e+5*r ≤ (d+5*i)+(e+5*j)) (W_mul (hp i) (hq j))

theorem constant {d : ℕ} {a : S K} (ha : a ∈ W d) : HasWeights d (𝒞 a) := by
  intro r
  cases r with
  | zero => simpa using ha
  | succ r => simp

theorem one : HasWeights 0 (1 : Polynomial (S K)) := by
  apply constant
  intro n hn; omega

theorem root {p : Dual} (hp : p ∈ cartan) : HasWeights 2 (rootPoly p : Polynomial (S K)) := by
  have h := approx_cartan (0 : K) p hp
  intro r
  cases r with
  | zero => rw [(PairCoeff.root (K := K) p).const]; exact h.base
  | succ r =>
    cases r with
    | zero =>
      rw [(PairCoeff.root (K := K) p).first,rs_shift 1 p.2]
      exact Ideal.mul_mem_left _ _ h.linear
    | succ r =>
      simp only [rootPoly,Polynomial.coeff_add,Polynomial.coeff_C_succ,
        Polynomial.coeff_X_mul,add_zero]
      exact Ideal.zero_mem _

end HasWeights

theorem prod_hasWeights (l : List (Polynomial (S K))) (h : ∀ p ∈ l, HasWeights 2 p) :
    HasWeights (2*l.length) l.prod := by
  induction l with
  | nil => exact HasWeights.one
  | cons a l ih =>
    simp only [List.length_cons,Nat.mul_succ,List.prod_cons]
    rw [add_comm (2*l.length) 2]
    exact (h a (by simp)).mul (ih (fun p hp => h p (by simp [hp])))

theorem elem_hasWeights (l : List (Polynomial (S K))) (h : ∀ p ∈ l, HasWeights 2 p) (j : ℕ) :
    HasWeights (4*j) (readEntry 0 (elemPoly l) j) := by
  induction l generalizing j with
  | nil => cases j <;> first | exact HasWeights.one | exact HasWeights.zero _
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun p hp => h p (by simp [hp]))
    let lS := elemPoly l
    have hs : readEntry 0 (elemPoly (a::l)) j =
       readEntry 0 lS j + readEntry 0 (0 :: lS.map ((a*a)*·)) j := by
      rw [show elemPoly (a::l) = List.zipWith (·+·) (lS ++ [0])
        (0 :: lS.map ((a*a)*·)) from rfl]
      have hv := readEntry_zip (·+·) (0 : Polynomial (S K)) (0 : Polynomial (S K)) j (lS ++ [0])
          (0 :: lS.map ((a*a)*·)) (by simp)
      simp only [zero_add] at hv
      rw [readEntry_append (0 : Polynomial (S K)) lS j] at hv
      exact hv
    rw [hs]
    apply HasWeights.add (hl j)
    cases j with
    | zero => exact HasWeights.zero _
    | succ j =>
      have hs' : readEntry 0 (0 :: lS.map ((a*a)*·)) (j+1) =
          a*a * readEntry 0 lS j := by
        change readEntry 0 (lS.map ((a*a)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((a*a)*·) 0 lS j
      rw [hs',Nat.mul_succ,add_comm (4*j)]
      exact (ha.mul ha).mul (hl j)

theorem Ppoly_hasWeights : HasWeights 10 (Ppoly : Polynomial (S K)) :=
  prod_hasWeights (cartan.map (rootPoly (K := K)))
    (by simp only [List.mem_map]; rintro p ⟨d,hd,rfl⟩; exact HasWeights.root hd)

theorem Epoly_hasWeights (j : ℕ) : HasWeights (4*j) (Epoly j : Polynomial (S K)) :=
  elem_hasWeights _ (by simp only [List.mem_map]; rintro p ⟨d,hd,rfl⟩; exact HasWeights.root hd) j

theorem Hpoly_hasWeights : HasWeights 16 (Hpoly : Polynomial (S K)) := by
  have hx : (𝕏^2 : S K) ∈ W 16 := by
    have h := native_above (K := K) (j := 16) (p := [(⟨0,0,0,2⟩,1)]) (by decide +kernel)
    simpa [native,mono_factor_coords] using h
  have hy : (𝕐 : S K) ∈ W 4 := by simpa only [pow_one] using y_pow_weight (K := K) 1
  have hz : (ℤz^2 : S K) ∈ W 12 := by simpa only [pow_two] using W_mul (K := K) z_weight z_weight
  have hw : (𝕐*ℤz^2 : S K) ∈ W 16 := W_mul (a:=4) (b:=12) hy hz
  have h0 := HasWeights.constant (Ideal.add_mem (W 16) hx hw)
  have hp := (HasWeights.constant (Ideal.mul_mem_left (W 6) (C (2:K)) z_weight)).mul Ppoly_hasWeights
  have e0 := (Epoly_hasWeights (K := K) 0).mul (HasWeights.constant (y_pow_weight 4))
  have e1 := (Epoly_hasWeights (K := K) 1).mul (HasWeights.constant (y_pow_weight 3))
  have e2 := (Epoly_hasWeights (K := K) 2).mul (HasWeights.constant (y_pow_weight 2))
  have e3 := (Epoly_hasWeights (K := K) 3).mul (HasWeights.constant hy)
  have e4 := Epoly_hasWeights (K := K) 4
  exact (((((h0.add hp).add e0).sub e1).add e2).sub e3).add e4

theorem Hpoly_nonlinear_weight {r : ℕ} (hr : 2 ≤ r) :
    (Hpoly : Polynomial (S K)).coeff r ∈ W 26 :=
  W_anti (by omega : 26 ≤ 16+5*r) (Hpoly_hasWeights r)

end HigherReconstruction.D5Contact.Formal

