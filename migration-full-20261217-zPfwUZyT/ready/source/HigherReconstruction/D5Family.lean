import HigherReconstruction.D5Filtered

/-!
# The original D₅ family and its first variation

Source: `Reconstruction_of_Hypersurfaces.tex`, lines 3167–3230, 4201–4207.
All identities are in the actual formal power-series ring. Rows of integers
used in the contact certificate are linked to polynomials in the variable t.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
open MvPowerSeries (C X monomial)
open V
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

def rowS : Row → S K
  | [] => 0
  | a :: as => C (a : K) + 𝕋 * rowS as

theorem rowS_add (a b : Row) : (rowS (rowAdd a b) : S K) = rowS a + rowS b := by
  induction a generalizing b with
  | nil => simp [rowAdd,rowS]
  | cons a as ih =>
    cases b with
    | nil => simp [rowAdd,rowS]
    | cons b bs =>
      rw [rowAdd,rowS,rowS,rowS,ih, Int.cast_add, map_add]
      ring

theorem rowS_scale (z : ℤ) (a : Row) : (rowS (rowScale z a) : S K) = C (z : K) * rowS a := by
  induction a with
  | nil => simp [rowS,rowScale]
  | cons a as ih =>
    rw [rowScale,List.map_cons,rowS,rowS,Int.cast_mul,map_mul]
    rw [show (List.map (z * ·) as) = rowScale z as from rfl, ih]
    ring

theorem rowS_mul (a b : Row) : (rowS (rowMul a b) : S K) = rowS a * rowS b := by
  induction a with
  | nil => simp [rowMul,rowS]
  | cons a as ih => rw [rowMul,rowS_add,rowS_scale,rowS,rowS,Int.cast_zero,map_zero,
      zero_add,ih]; ring

def rowMono (i j k : ℕ) (a : Row) : Poly :=
  (a.zipIdx i).filterMap fun (c,n) => some (⟨n,j,k,0⟩,c)

theorem mono_factor_coords (i j k l : ℕ) (c : K) :
    monomial (exponent ⟨i,j,k,l⟩) c = 𝕋^i * 𝕐^j * ℤz^k * 𝕏^l * C c := by
  rw [monomial_factor]; ring

theorem native_rowMono (i j k : ℕ) (a : Row) :
    (native (rowMono i j k a) : S K) = 𝕋^i * 𝕐^j * ℤz^k * rowS a := by
  induction a generalizing i with
  | nil => simp [native, rowMono,rowS]
  | cons a as ih =>
    rw [show rowMono i j k (a :: as) = (⟨i,j,k,0⟩,a) :: rowMono (i+1) j k as from rfl,
      native, mono_factor_coords, ih, rowS, pow_succ]
    ring

def termsAux (c : ℤ) (i j k : ℕ) (a : Row) : Poly :=
  (a.zipIdx i).filterMap fun (b,n) =>
    if c*b = 0 then none else some (⟨n,j,k,0⟩, c*b)

theorem native_termsAux (c : ℤ) (i j k : ℕ) (a : Row) :
    (native (termsAux c i j k a) : S K) = C (c : K) * native (rowMono i j k a) := by
  induction a generalizing i with
  | nil => simp [native,termsAux,rowMono]
  | cons a as ih =>
    rw [show termsAux c i j k (a :: as) =
      (if c*a=0 then termsAux c (i+1) j k as else
        (⟨i,j,k,0⟩, c*a) :: termsAux c (i+1) j k as) from by by_cases h : c*a=0 <;> simp only [termsAux,List.zipIdx_cons,List.filterMap_cons, h, if_pos, if_false]]
    rw [show rowMono i j k (a :: as) = (⟨i,j,k,0⟩,a) :: rowMono (i+1) j k as from rfl,
      native, mul_add, mono_factor_coords]
    have mono : monomial (exponent ⟨i,j,k,0⟩) ((c*a : ℤ) : K) =
        C (c : K) * (𝕋^i * 𝕐^j * ℤz^k * 𝕏^0 * C (a : K)) := by
      rw [mono_factor_coords,Int.cast_mul,map_mul]; ring
    by_cases h : c*a=0
    · rw [if_pos h,ih,← mono,h,Int.cast_zero,map_zero,zero_add]
    · rw [if_neg h,native,ih,mono]

theorem native_terms (c : ℤ) (j k : ℕ) (a : Row) :
    (native (terms c j k a) : S K) = C (c : K) * 𝕐^j * ℤz^k * rowS a := by
  change (native (termsAux c 0 j k a) : S K) = _
  rw [native_termsAux,native_rowMono,pow_zero,one_mul]; ring

theorem rowS_terms (a : Row) : (rowS a : S K) = native (terms 1 0 0 a) := by
  rw [native_terms]; simp


/-- D₅ jet, with denominator Nᵈ (d counts Cartan-root factors). -/
def rs (d : ℕ) (a : Row) : S K := C ((N : K)⁻¹^d) * rowS a

theorem rs_add (d : ℕ) (a b : Row) : (rs d (rowAdd a b) : S K) = rs d a + rs d b := by
  simp only [rs, rowS_add, mul_add]

theorem rs_mul (d e : ℕ) (a b : Row) :
    (rs (d+e) (rowMul a b) : S K) = rs d a * rs e b := by
  simp only [rs, rowS_mul, pow_add, map_mul]
  ring

def epsilon (c : K) : S K := C (c * (N : K)⁻¹^3)

def approxAt (c : K) (d : ℕ) (p : Dual) := rs d p.1 + epsilon c * rs d p.2

/-- Weight gain 5 for one ε and at least 10 for the nonlinear remainder. -/
structure Approx (c : K) (d n : ℕ) (p : Dual) (a : S K) : Prop where
  base : (rs d p.1 : S K) ∈ W n
  linear : (rs d p.2 : S K) ∈ W (n+5)
  rem : ∃ r : S K, r ∈ W (n+10) ∧ a - approxAt c d p = epsilon c ^ 2 * r

namespace Approx
theorem error {c : K} {d n : ℕ} {p : Dual} {a : S K} (h : Approx c d n p a) :
    a - approxAt c d p ∈ W (n+10) := by
  obtain ⟨b,hb,he⟩ := h.rem
  rw [he]; exact Ideal.mul_mem_left _ _ hb

theorem at_zero {d n : ℕ} {p : Dual} {a : S K} (h : Approx (0 : K) d n p a) :
    a = rs d p.1 := by
  obtain ⟨b,_,he⟩ := h.rem
  exact sub_eq_zero.mp (by simpa [approxAt,epsilon] using he)

theorem approx_mem {c : K} {d n : ℕ} {p : Dual} {a : S K} (h : Approx c d n p a) :
    approxAt c d p ∈ W n :=
  Ideal.add_mem _ h.base (Ideal.mul_mem_left _ _ (W_anti (by omega) h.linear))

theorem mem {c : K} {d n : ℕ} {p : Dual} {a : S K} (h : Approx c d n p a) :
    a ∈ W n := by
  have ha := Ideal.add_mem _ (W_anti (by omega : n ≤ n+10) h.error) h.approx_mem
  simpa only [sub_add_cancel] using ha

theorem add {c : K} {d n : ℕ} {p q : Dual} {a b : S K}
    (hp : Approx c d n p a) (hq : Approx c d n q b) :
    Approx c d n (dAdd p q) (a+b) where
  base := by
    simp only [dAdd,rs_add]
    exact Ideal.add_mem _ hp.base hq.base
  linear := by
    simp only [dAdd,rs_add]
    exact Ideal.add_mem _ hp.linear hq.linear
  rem := by
    have he : a+b - approxAt c d (dAdd p q) =
        (a - approxAt c d p) + (b - approxAt c d q) := by
      simp only [approxAt,dAdd,rs_add]; ring
    obtain ⟨x,hx,ex⟩ := hp.rem
    obtain ⟨y,hy,ey⟩ := hq.rem
    refine ⟨x+y, Ideal.add_mem _ hx hy, ?_⟩
    rw [he,ex,ey]
    ring

theorem mul {c : K} {d e n m : ℕ} {p q : Dual} {a b : S K}
    (hp : Approx c d n p a) (hq : Approx c e m q b) :
    Approx c (d+e) (n+m) (dMul p q) (a*b) where
  base := by
    simp only [dMul,rs_mul]
    exact W_mul (a := n) (b := m) hp.base hq.base
  linear := by
    simp only [dMul,rs_add,rs_mul]
    apply Ideal.add_mem
    · exact W_anti (by omega : n+m+5 ≤ (n+5)+m) (W_mul hp.linear hq.base)
    · exact W_anti (by omega : n+m+5 ≤ n+(m+5)) (W_mul hp.base hq.linear)
  rem := by
    have he : a*b - approxAt c (d+e) (dMul p q) =
        (a - approxAt c d p) * b + approxAt c d p * (b - approxAt c e q) +
          epsilon c ^ 2 * (rs d p.2 * rs e q.2) := by
      simp only [approxAt,dMul,rs_add,rs_mul]; ring
    obtain ⟨x,hx,ex⟩ := hp.rem
    obtain ⟨y,hy,ey⟩ := hq.rem
    refine ⟨x*b + approxAt c d p*y + rs d p.2 * rs e q.2, ?_, ?_⟩
    · refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
      · exact W_anti (by omega : n+m+10 ≤ (n+10)+m) (W_mul hx hq.mem)
      · exact W_anti (by omega : n+m+10 ≤ n+(m+10)) (W_mul hp.approx_mem hy)
      · exact W_anti (by omega : n+m+10 ≤ (n+5)+(m+5)) (W_mul hp.linear hq.linear)
    · rw [he,ex,ey]; ring

def dq : Dual := ([],[])

theorem zero (c : K) (d n : ℕ) : Approx c d n dq 0 := by
  refine ⟨?_,?_,0,?_,?_⟩ <;> simp [rs,dq,rowS,approxAt]

theorem one (c : K) : Approx c 0 0 dOne 1 := by
  constructor
  · intro n hn; omega
  · simp [dOne,rs,rowS]
  · exact ⟨0,Ideal.zero_mem _,by simp [dOne,rs,rowS,approxAt]⟩

end Approx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem approx_cartan (c : K) (p : Dual) (hp : p ∈ cartan) :
    Approx c 1 2 p (approxAt c 1 p) := by
  have check : cartan.all (fun d => above 2 (terms 1 0 0 d.1) &&
      above 7 (terms 1 0 0 d.2)) = true := by decide +kernel
  have hs := List.all_eq_true.mp check p hp
  simp only [Bool.and_eq_true] at hs
  have hbase : (rowS p.1 : S K) ∈ W 2 := by
    rw [rowS_terms]; exact native_above hs.1
  have hlinear : (rowS p.2 : S K) ∈ W 7 := by
    rw [rowS_terms]; exact native_above hs.2
  exact ⟨Ideal.mul_mem_left _ _ hbase, Ideal.mul_mem_left _ _ hlinear, 0, Ideal.zero_mem _, by simp⟩



/-- The unscaled elementary symmetric coefficients of the actual squared roots.
The order is e₀,e₁,…, just as in the integer dual certificate. -/
def elemS : List (S K) → List (S K)
  | [] => [1]
  | b :: bs =>
    let p := elemS bs
    List.zipWith (· + ·) (p ++ [0]) (0 :: p.map (b*b*·))

def readEntry {A : Type*} (a : A) (l : List A) (j : ℕ) := (l[j]?).getD a

theorem readEntry_zip {A B D : Type*} (f : A → B → D) (a : A) (b : B) (j : ℕ)
    (l : List A) (m : List B) (h : l.length = m.length) :
    readEntry (f a b) (List.zipWith f l m) j =
      f (readEntry a l j) (readEntry b m j) := by
  induction l generalizing m j with
  | nil => cases m <;> simp_all [readEntry]
  | cons x l ih =>
    cases m with
    | nil => simp at h
    | cons y m =>
      cases j with
      | zero => rfl
      | succ j =>
        exact ih j m (by simpa only [List.length_cons,Nat.succ.injEq] using h)

theorem readEntry_map {A B : Type*} (f : A → B) (a : A) (l : List A) (j : ℕ) :
    readEntry (f a) (l.map f) j = f (readEntry a l j) := by
  unfold readEntry
  rw [List.getElem?_map]
  cases l[j]? <;> rfl

theorem readEntry_append {A : Type*} (a : A) (l : List A) (j : ℕ) :
    readEntry a (l ++ [a]) j = readEntry a l j := by
  induction l generalizing j with
  | nil => cases j <;> rfl
  | cons b l ih => cases j with
    | zero => rfl
    | succ j => exact ih j

theorem elem_approx (c : K) (l : List Dual)
    (h : ∀ p ∈ l, Approx c 1 2 p (approxAt c 1 p)) (j : ℕ) :
    Approx c (2*j) (4*j) (readEntry Approx.dq (elem l) j)
      (readEntry 0 (elemS (l.map (approxAt c 1))) j) := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => exact Approx.one c
    | succ j => exact Approx.zero _ _ _
  | cons p l ih =>
    let a := approxAt c 1 p
    have hp := h p (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    let d := dMul p p
    have hz : Approx c 2 4 d (a*a) := hp.mul hp
    let lD := elem l
    let lS := elemS (l.map (approxAt c 1))
    have hD (j : ℕ) :
        readEntry Approx.dq (elem (p::l)) j =
          dAdd (readEntry Approx.dq lD j) (readEntry Approx.dq (Approx.dq :: lD.map (dMul d)) j) := by
      rw [show elem (p::l) = List.zipWith dAdd (lD ++ [Approx.dq])
        (Approx.dq :: lD.map (dMul d)) from rfl,
        ]
      simpa only [show dAdd Approx.dq Approx.dq = Approx.dq from rfl,readEntry_append]
        using readEntry_zip dAdd Approx.dq Approx.dq j (lD ++ [Approx.dq])
          (Approx.dq :: lD.map (dMul d)) (by simp)
    have hS (j : ℕ) :
        readEntry 0 (elemS ((p::l).map (approxAt c 1))) j =
          readEntry 0 lS j + readEntry 0 (0 :: lS.map ((a*a)*·)) j := by
      rw [show elemS ((p::l).map (approxAt c 1)) = List.zipWith (·+·) (lS ++ [0])
        (0 :: lS.map ((a*a)*·)) from rfl]
      have hv := readEntry_zip (·+·) (0 : S K) (0 : S K) j (lS ++ [0])
          (0 :: lS.map ((a*a)*·)) (by simp)
      simp only [zero_add] at hv
      rw [readEntry_append (0 : S K) lS j] at hv
      exact hv
    rw [hD,hS]
    apply Approx.add (hl j)
    cases j with
    | zero => exact Approx.zero c 0 0
    | succ j =>
      have hS' : readEntry 0 (0 :: lS.map ((a*a)*·)) (j+1) =
          a*a * readEntry 0 lS j := by
        change readEntry 0 (lS.map ((a*a)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((a*a)*·) 0 lS j
      rw [hS',Nat.mul_succ,Nat.mul_succ,add_comm (2*j),add_comm (4*j)]
      have hh := hz.mul (hl j)
      change Approx c (2+2*j) (4+4*j) (dMul d (readEntry Approx.dq lD j))
        (a*a * readEntry 0 lS j) at hh
      change Approx c (2+2*j) (4+4*j) (readEntry Approx.dq (lD.map (dMul d)) j) _
      simp only [readEntry,List.getElem?_map] at hh ⊢
      cases hj : lD[j]? with
      | some q => simpa [hj] using hh
      | none =>
        have ha : Approx c (2+2*j) (4+4*j) Approx.dq 0 := Approx.zero .. 
        obtain ⟨r,hr,he⟩ := hh.rem
        refine ⟨ha.base,ha.linear,r,hr,?_⟩
        simpa [readEntry,hj,approxAt,dMul,Approx.dq,rs,rowS,rowS_mul,rowS_add] using he



def roots (c : K) : List (S K) := cartan.map (approxAt c 1)

def P_c (c : K) : S K := (roots c).prod

def E_c (c : K) (j : ℕ) : S K := readEntry 0 (elemS (roots c)) j

def P_dual : Dual := cartan.foldr dMul dOne
def E_dual (j : ℕ) : Dual := readEntry Approx.dq (elem cartan) j

theorem approx_prod (c : K) (l : List Dual) (h : ∀ p ∈ l, Approx c 1 2 p (approxAt c 1 p)) :
    Approx c l.length (2*l.length) (l.foldr dMul dOne) ((l.map (approxAt c 1)).prod) := by
  induction l with
  | nil => exact Approx.one c
  | cons p l ih =>
    simp only [List.length_cons,List.foldr_cons,List.map_cons,List.prod_cons,
      Nat.mul_add,Nat.mul_one]
    rw [add_comm l.length 1,add_comm (2*l.length) 2]
    exact (h p (by simp)).mul (ih (fun q hq => h q (by simp [hq])))

theorem P_approx (c : K) : Approx c 5 10 P_dual (P_c c) :=
  approx_prod c cartan (fun p h => approx_cartan c p h)

theorem E_approx (c : K) (j : ℕ) : Approx c (2*j) (4*j) (E_dual j) (E_c c j) :=
  elem_approx c cartan (fun p h => approx_cartan c p h) j

/-- The factor product using the actual roots, written with an arbitrary Y. -/
def F_c (c : K) (Y : S K) : S K := ((roots c).map (fun a => Y-a*a)).prod

/-- The monic quotient [F_c(Y)−F_c(0)]/Y. -/
def G_c (c : K) (Y : S K) : S K :=
  E_c c 0 * Y^4 - E_c c 1 * Y^3 + E_c c 2 * Y^2 - E_c c 3 * Y + E_c c 4

theorem productF (a b c d e Y : S K) :
    let E := fun j => readEntry (0 : S K) (elemS [a,b,c,d,e]) j
    (Y-a*a)*(Y-b*b)*(Y-c*c)*(Y-d*d)*(Y-e*e) -
      (-a*a)*(-b*b)*(-c*c)*(-d*d)*(-e*e) =
    Y * (E 0*Y^4 - E 1*Y^3 + E 2*Y^2 - E 3*Y + E 4) := by
  simp [elemS,readEntry,List.zipWith,mul_add,add_mul]
  ring

theorem G_quotient (c : K) (Y : S K) : Y * G_c c Y = F_c c Y - F_c c 0 := by
  let a := approxAt c 1 (arc 1, v (arc (-1)) (arc 2) (arc 3) (arc 4))
  let b := approxAt c 1 (arc (-1), v (arc 1) (arc 2) (arc 3) (arc 4))
  let d := approxAt c 1 (arc 2, v (arc 1) (arc (-1)) (arc 3) (arc 4))
  let e := approxAt c 1 (arc 3, v (arc 1) (arc (-1)) (arc 2) (arc 4))
  let f := approxAt c 1 (arc 4, v (arc 1) (arc (-1)) (arc 2) (arc 3))
  have hr : roots c = [a,b,d,e,f] := rfl
  unfold G_c E_c F_c
  rw [hr]
  rw [← productF a b d e f Y]
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,sub_eq_add_neg,
    zero_add,neg_mul]
  ring

/-- Exactly X²+YZ²+2P(ξ)Z+G_ξ(Y), with parameters in K. -/
def H_c (c : K) : S K := 𝕏^2 + 𝕐*ℤz^2 + C (2:K)*ℤz*P_c c + G_c c 𝕐



theorem rs_cons (d : ℕ) (a : ℤ) (as : Row) :
    (rs d (a :: as) : S K) =
      C ((N : K)⁻¹ ^ d * (a : K)) + 𝕋 * rs d as := by
  simp only [rs,rowS,map_mul]; ring

theorem rs_nil (d : ℕ) : (rs d [] : S K) = 0 := by simp [rs,rowS]

theorem arc_formula [CharZero K] (a : ℤ) (ha : a ∈ [1,-1,2,3,4]) :
    (rs 1 (arc a) : S K) =
      𝕋^2 * (C (a : K) + C (8/(a : K)) * 𝕋 -
        C (36/(a : K)^3) * 𝕋^2 + C (1000/(3*(a : K)^5)) * 𝕋^3) := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
  rcases ha with h|h|h|h|h <;> subst a
  all_goals
    simp only [arc,rs_cons,rs_nil,Int.cast_zero,mul_zero,map_zero,zero_add,add_zero]
    norm_num [N, map_neg]
    ring

theorem rowMul_starts_zero (a b : Row) : ∃ r, rowMul (0::a) b = 0::r := by
  cases b <;> simp [rowMul,rowScale,rowAdd]

theorem unshift_mul (a b d e : Row) :
    (𝕋 * rs 4 (v (0::a) b d e) : S K) =
      (rs 1 (0::a) * rs 1 b) * (rs 1 d * rs 1 e) := by
  obtain ⟨ab,hab⟩ := rowMul_starts_zero a b
  obtain ⟨r,hr⟩ := rowMul_starts_zero ab (rowMul d e)
  rw [← rs_mul 1 1, ← rs_mul 1 1, ← rs_mul 2 2]
  change 𝕋 * rs 4 ((rowMul (rowMul (0::a) b) (rowMul d e)).tail) = _
  rw [hab,hr,rs_cons]
  simp

/-- The same proof works with Y, so both exact divisions in the source are unique. -/
theorem X_mul_injective (w : V) : Function.Injective ((X w : S K) * ·) := by
  intro f g h
  ext i
  have he := congrArg (MvPowerSeries.coeff (Finsupp.single w 1 + i)) h
  unfold MvPowerSeries.X at he
  simpa only [MvPowerSeries.coeff_add_monomial_mul, one_mul] using he

theorem q_over_t (a b d e : ℤ) :
    (𝕋 * rs 4 (v (arc a) (arc b) (arc d) (arc e)) : S K) =
      (rs 1 (arc a) * rs 1 (arc b)) * (rs 1 (arc d) * rs 1 (arc e)) := by
  exact unshift_mul _ _ _ _

theorem xi_formula (c : K) (a b d e f : ℤ) :
    (approxAt c 1 (arc a, v (arc b) (arc d) (arc e) (arc f)) : S K) =
      rs 1 (arc a) + C c * rs 4 (v (arc b) (arc d) (arc e) (arc f)) := by
  simp only [approxAt,epsilon,rs,map_mul,pow_one]
  rw [pow_succ _ 3,map_mul]
  ring



/-- The common-denominator H and δ are not independent copies of the equation. -/
def shape (p : Dual → Row) : S K :=
  C (2:K) * ℤz * rs 5 (p P_dual) +
    rs 0 (p (E_dual 0)) * 𝕐^4 - rs 2 (p (E_dual 1)) * 𝕐^3 +
    rs 4 (p (E_dual 2)) * 𝕐^2 - rs 6 (p (E_dual 3)) * 𝕐 +
      rs 8 (p (E_dual 4))

theorem normal_append (h : ℕ) (a b : Poly) :
    (normal h (a++b) : S K) = normal h a + normal h b := by
  simp only [normal,native_append,mul_add]

theorem power_scale [CharZero K] (a : ℤ) {d e : ℕ} (he : e ≤ d) :
    (N : K)⁻¹ ^ d * ((a*N^(d-e) : ℤ) : K) = (a : K) * (N : K)⁻¹^e := by
  have hn : (N : K) ≠ 0 := by norm_num [N]
  push_cast
  calc
    (N : K)⁻¹ ^ d * ((a : K)*(N : K)^(d-e)) =
      (a : K) * (N : K)⁻¹^e * ((N : K)⁻¹ ^ (d-e) * (N : K) ^ (d-e)) := by
        rw [show d = e+(d-e) from (Nat.add_sub_of_le he).symm, pow_add]
        have hd : e+(d-e)-e = d-e := by omega
        rw [hd]
        ring
    _ = _ := by rw [←mul_pow,inv_mul_cancel₀ hn,one_pow,mul_one]

theorem normal_terms [CharZero K] (a : ℤ) (d e j k : ℕ) (l : Row) (he : e ≤ d) :
    (normal d (terms (a*N^(d-e)) j k l) : S K) =
      C (a : K)*𝕐^j*ℤz^k*rs e l := by
  simp only [normal,native_terms,rs]
  have h := congrArg (fun z : K => C z : K → S K) (power_scale a he)
  simp only [map_mul] at h
  calc
    _ = (C ((N : K)⁻¹ ^ d)* C (((a*N^(d-e) : ℤ) : K)))*𝕐^j*ℤz^k*rowS l := by ring
    _ = _ := by rw [h]; ring

set_option maxRecDepth 8192 in
theorem shape_slots :
    ((elem cartan).take 5).zipIdx =
      [(E_dual 0,0),(E_dual 1,1),(E_dual 2,2),(E_dual 3,3),(E_dual 4,4)] := rfl

theorem surface_shape [CharZero K] (p : Dual → Row) :
    (normal 8 (surface p) : S K) = shape p := by
  unfold surface
  rw [shape_slots, ← show P_dual = cartan.foldr dMul dOne from rfl]
  simp only [List.flatMap_cons,List.flatMap_nil, List.append_nil, normal_append]
  change normal 8 (terms (2*N^3) 0 1 (p P_dual)) +
      (normal 8 (terms (1*N^8) 4 0 (p (E_dual 0))) +
        (normal 8 (terms (-1*N^6) 3 0 (p (E_dual 1))) +
          (normal 8 (terms (1*N^4) 2 0 (p (E_dual 2))) +
            (normal 8 (terms (-1*N^2) 1 0 (p (E_dual 3))) +
              normal 8 (terms (1*N^0) 0 0 (p (E_dual 4))))))) = _
  rw [normal_terms 2 8 5 0 1 _ (by decide), normal_terms 1 8 0 4 0 _ (by decide),
      normal_terms (-1) 8 2 3 0 _ (by decide), normal_terms 1 8 4 2 0 _ (by decide),
      normal_terms (-1) 8 6 1 0 _ (by decide), normal_terms 1 8 8 0 0 _ (by decide)]
  simp only [shape,pow_zero,pow_one,Int.cast_one,map_one,Int.cast_neg,map_neg]
  ring

theorem top_normal [CharZero K] :
    (normal 8 [(⟨0,0,0,2⟩,N^8),(⟨0,1,2,0⟩,N^8)] : S K) = 𝕏^2 + 𝕐*ℤz^2 := by
  have hN : (N : K) ≠ 0 := by norm_num [N]
  have he : (C ((N : K)⁻¹ ^ 8) * C ((N : K)^8) : S K) = 1 := by
    rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hN,one_pow,map_one]
  simp only [normal,native,mono_factor_coords,pow_zero,pow_one,one_mul,mul_one,
    Int.cast_pow,add_zero,mul_add]
  calc
    _ = 𝕏^2 * (C ((N : K)⁻¹ ^ 8) * C ((N : K)^8)) +
      (𝕐*ℤz^2) * (C ((N : K)⁻¹ ^ 8) * C ((N : K)^8)) := by ring
    _ = _ := by rw [he,mul_one,mul_one]

theorem H_shape [CharZero K] : (H : S K) = 𝕏^2 + 𝕐*ℤz^2 + shape Prod.fst := by
  rw [H, equation, normal_append, top_normal, surface_shape]

theorem delta_shape [CharZero K] : (δ : S K) = C ((N : K)⁻¹ ^ 3) * shape Prod.snd := by
  rw [δ,delta,← surface_shape]
  simp only [normal,show (11 : ℕ) = 3+8 from rfl,pow_add,map_mul,mul_assoc]

def approxH (c : K) : S K :=
  𝕏^2 + 𝕐*ℤz^2 + C (2:K)*ℤz*approxAt c 5 P_dual +
    approxAt c 0 (E_dual 0)*𝕐^4 - approxAt c 2 (E_dual 1)*𝕐^3 +
    approxAt c 4 (E_dual 2)*𝕐^2 - approxAt c 6 (E_dual 3)*𝕐 +
       approxAt c 8 (E_dual 4)

theorem approxH_exact [CharZero K] (c : K) : approxH c = H + C c * δ := by
  simp only [approxH, H_shape, delta_shape, shape, approxAt, epsilon, map_mul]
  ring



theorem y_pow_weight (j : ℕ) : (𝕐^j : S K) ∈ W (4*j) := by
  have h : above (4*j) [(⟨0,j,0,0⟩,1)] = true := by simp [above,weight]
  simpa [native,mono_factor_coords] using native_above (K := K) h

theorem z_weight : (ℤz : S K) ∈ W 6 := by
  have h := native_above (K := K) (j := 6) (p := [(⟨0,0,1,0⟩,1)]) (by decide +kernel)
  simpa [native,mono_factor_coords] using h

variable [CharZero K]

/-- The *original* family satisfies H_c = H+cδ+c²R_c with R_c of weight ≥26.
Three Cartan-denominator powers for ε are a unit, so do not affect W. -/
theorem family_first_variation (c : K) :
    ∃ r : S K, r ∈ W 26 ∧ H_c c - (H+C c*δ) = C c^2*r := by
  obtain ⟨p,hp,ep⟩ := (P_approx c).rem
  obtain ⟨r0,h0,e0⟩ := (E_approx c 0).rem
  obtain ⟨r1,h1,e1⟩ := (E_approx c 1).rem
  obtain ⟨r2,h2,e2⟩ := (E_approx c 2).rem
  obtain ⟨r3,h3,e3⟩ := (E_approx c 3).rem
  obtain ⟨r4,h4,e4⟩ := (E_approx c 4).rem
  let R : S K := C (2:K)*ℤz*p + r0*𝕐^4 - r1*𝕐^3 + r2*𝕐^2 - r3*𝕐 + r4
  have hR : R ∈ W 26 := by
    refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.sub_mem _
      (Ideal.add_mem _ ?_ ?_) ?_) ?_) ?_) h4
    · rw [mul_assoc]; exact Ideal.mul_mem_left _ _ (W_mul (a:=6) (b:=20) z_weight hp)
    · exact W_mul (a:=10) (b:=16) h0 (y_pow_weight 4)
    · exact W_mul (a:=14) (b:=12) h1 (y_pow_weight 3)
    · exact W_mul (a:=18) (b:=8) h2 (y_pow_weight 2)
    · simpa only [pow_one] using W_mul (a:=22) (b:=4) h3 (y_pow_weight 1)
  refine ⟨C ((N : K)⁻¹ ^ 6)*R, Ideal.mul_mem_left _ _ hR,?_⟩
  rw [← approxH_exact]
  calc
    _ = C (2:K)*ℤz*(P_c c - approxAt c 5 P_dual) +
        (E_c c 0 - approxAt c 0 (E_dual 0))*𝕐^4 -
        (E_c c 1 - approxAt c 2 (E_dual 1))*𝕐^3 +
        (E_c c 2 - approxAt c 4 (E_dual 2))*𝕐^2 -
        (E_c c 3 - approxAt c 6 (E_dual 3))*𝕐 +
        (E_c c 4 - approxAt c 8 (E_dual 4)) := by
      simp only [H_c,G_c,approxH]; ring
    _ = _ := by
      rw [ep,e0,e1,e2,e3,e4]
      simp only [epsilon,map_mul,show (6 : ℕ) = 3*2 from rfl,pow_mul,map_pow,R]
      ring

theorem H_c_zero : (H_c (0 : K) : S K) = H := by
  obtain ⟨r,_,he⟩ := family_first_variation (0 : K)
  exact sub_eq_zero.mp (by simpa using he)

theorem H_c_mod26 (c : K) : (H_c c : S K) - (H+C c*δ) ∈ W 26 := by
  obtain ⟨r,hr,he⟩ := family_first_variation c
  rw [he]
  exact Ideal.mul_mem_left _ _ hr

theorem H_c_mod23 (c : K) : (H_c c : S K) - (H+C c*δ) ∈ W 23 :=
  W_anti (by decide : 23 ≤ 26) (H_c_mod26 c)

/-- Parameter separation for the source family, for normalized full-ring
operators only. Arbitrary-contact normalization is not an input theorem. -/
theorem family_distinguish {u : S K} {φ : S K →ₐ[K] S K} (h : Normalized u φ)
    {c c' : K} (he : u*φ (H_c c) - H_c c' ∈ W 23) : c = c' :=
  h.distinguish (H_c_mod23 c) (H_c_mod23 c') he

end HigherReconstruction.D5Contact.Formal
