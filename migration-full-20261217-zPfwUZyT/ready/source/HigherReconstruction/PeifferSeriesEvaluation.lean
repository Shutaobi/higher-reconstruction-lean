import HigherReconstruction.PeifferFiniteSeries

/-! # Evaluating the chosen parameter in a complete local k-algebra

A direct construction by recursion on finite jets, avoiding any separate
hypothesis that a chosen parameter already extends to a power series map.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k T : Type u} [Field k] [CommRing T] [Algebra k T]
  {I : Ideal T} {t : T} (ht : t ∈ I)


def approx (t : T) (p : O k) (n : ℕ) : T :=
  match n with
  | 0 => 0
  | j+1 => algebraMap k T (coeff 0 p) + t * approx t (tail p) j

include ht in
theorem approx_compatible (p : O k) {m n : ℕ} (h : m ≤ n) :
    approx t p m - approx t p n ∈ I^m := by
  induction m generalizing n p with
  | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
  | succ m ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      rw [approx,approx,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      exact Ideal.mul_mem_mul ht (ih _ (Nat.le_of_succ_le_succ h))

variable [IsAdicComplete I T]

include ht in
theorem exists_limit (p : O k) : ∃ y : T, ∀ n, approx t p n - y ∈ I^n := by
  have h {m n : ℕ} (e : m ≤ n) :
      approx t p m ≡ approx t p n [SMOD (I^m • ⊤ : Submodule T T)] :=
    SModEq.sub_mem.mpr (by simpa using approx_compatible ht p e)
  obtain ⟨y,hy⟩ := IsPrecomplete.prec (I:=I) (M:=T) inferInstance h
  exact ⟨y,fun n => by simpa using SModEq.sub_mem.mp (hy n)⟩

def value (ht : t ∈ I) (p : O k) : T := Classical.choose (exists_limit ht p)

theorem error_mem (p : O k) (n : ℕ) : approx t p n - value ht p ∈ I^n :=
  Classical.choose_spec (exists_limit ht p) n

theorem expansion (p : O k) :
    value ht p = algebraMap k T (coeff 0 p) + t * value ht (tail p) := by
  apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
  intro n
  apply SModEq.sub_mem.mpr
  have a := error_mem ht p n
  have b : approx t p n - (algebraMap k T (coeff 0 p) + t * value ht (tail p)) ∈ I^n := by
    cases n with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n =>
      rw [approx,add_sub_add_left_eq_sub,← mul_sub,pow_succ']
      exact Ideal.mul_mem_mul ht (error_mem ht (tail p) n)
  simpa using (I^n).sub_mem b a

include ht in
theorem contracting {V : Type*} (f : V → T) (step : V → V) (h : ∀ x, f x = t * f (step x))
    (x : V) : f x = 0 := by
  apply IsHausdorff.haus' (I:=I)
  intro n
  have e (y : V) : f y ∈ I^n := by
    induction n generalizing y with
    | zero => rw [pow_zero,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ n ih =>
      rw [h y,pow_succ']
      exact Ideal.mul_mem_mul ht (ih _)
  exact SModEq.sub_mem.mpr (by simpa using e x)

theorem add (p q : O k) : value ht (p+q) = value ht p + value ht q := by
  have ta (a b : O k) : tail (a+b) = tail a + tail b :=
    PowerSeries.ext (fun n => by simp [tail])
  apply sub_eq_zero.mp
  refine contracting ht (fun z : O k × O k => value ht (z.1+z.2) -
    (value ht z.1 + value ht z.2)) (fun z => (tail z.1,tail z.2)) ?_ (p,q)
  rintro ⟨a,b⟩
  dsimp only
  rw [expansion ht (a+b),expansion ht a,expansion ht b,map_add,map_add,ta,
    add_add_add_comm (algebraMap k T (coeff 0 a)) (t * _),add_sub_add_left_eq_sub,
    mul_sub,mul_add]

theorem scalar (c : k) (p : O k) :
    value ht (C c * p) = algebraMap k T c * value ht p := by
  have ta (a : O k) : tail (C c*a) = C c*tail a :=
    PowerSeries.ext (fun n => by simp [tail])
  apply sub_eq_zero.mp
  refine contracting ht (fun a => value ht (C c*a) - algebraMap k T c * value ht a)
    tail ?_ p
  intro a
  dsimp only
  rw [expansion ht (C c*a),expansion ht a,coeff_C_mul,map_mul,ta,
    mul_add,add_sub_add_left_eq_sub,mul_sub,mul_left_comm (algebraMap k T c)]

theorem constant (c : k) : value ht (C c) = algebraMap k T c := by
  have hz : value ht (0:O k) = 0 := by
    simpa using scalar ht (0:k) (0:O k)
  have e : tail (C c) = 0 := PowerSeries.ext (fun n => by simp [tail])
  rw [expansion,e,hz,mul_zero,add_zero,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem times_X (p : O k) : value ht (p*X) = t * value ht p := by
  have e : tail (p*X) = p := PowerSeries.ext (fun n => by simp [tail])
  rw [expansion,e,coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,
    mul_zero,map_zero,zero_add]

theorem product (p q : O k) : value ht (p*q) = value ht p * value ht q := by
  apply sub_eq_zero.mp
  refine contracting ht (fun a => value ht (a*q) - value ht a * value ht q)
    tail ?_ p
  intro a
  dsimp only
  have e : a*q = C (coeff 0 a) * q + (tail a*q)*X := by
    conv_lhs => lhs; rw [split_series a]
    rw [add_mul,mul_right_comm (tail a)]
  rw [e,add,scalar,times_X,expansion ht a,add_mul,add_sub_add_left_eq_sub,mul_sub,mul_assoc]

def evaluate (ht : t ∈ I) : O k →ₐ[k] T where
  toFun := value ht
  map_zero' := by simpa using constant ht (0:k)
  map_add' := add ht
  map_one' := by simpa using constant ht (1:k)
  map_mul' := product ht
  commutes' := constant ht

include k in
theorem evaluate_X : evaluate (k:=k) ht X = t := by
  change value ht (X:O k) = t
  have e : value ht (1:O k) = 1 := map_one (evaluate ht)
  simpa [e] using times_X ht (1:O k)

theorem unique (f : O k →ₐ[k] T) (h : f X = t) : f = evaluate ht := by
  apply AlgHom.ext
  intro p
  apply sub_eq_zero.mp
  refine contracting ht (fun a => f a - value ht a) tail ?_ p
  intro a
  dsimp only
  conv_lhs => lhs; rw [split_series a]
  rw [map_add,map_mul,← PowerSeries.algebraMap_eq,f.commutes,h,expansion,
    add_sub_add_left_eq_sub,mul_comm (f (tail a)),mul_sub]

#print axioms evaluate
#print axioms evaluate_X
#print axioms unique
end HigherReconstruction.ResidueDual.Series

