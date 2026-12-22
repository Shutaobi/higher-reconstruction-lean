import HigherReconstruction.D5SectionJets

/-!
# The low-weight Y order contradiction in the actual family

The remaining hypotheses at the call site of the criterion are stated:
order one for the barred t, and high order of both barred partials.
No ordinary-to-weighted theorem is asserted by this module.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Singular

open MvPowerSeries (C X)
open V
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
local notation "C₁" => PowerSeries.C

set_option maxRecDepth 8192

/-- The kernel of one partial derivative is a K-subalgebra. -/
def partialConstants (j : V) : Subalgebra K (S K) where
  carrier := {f | deriv j f = 0}
  zero_mem' := by change deriv j (0:S K)=0; simpa using deriv_C j (0:K)
  one_mem' := by change deriv j (1:S K)=0; simpa using deriv_C j (1:K)
  add_mem' := by intro a b ha hb; change deriv j (a+b)=0; rw [deriv_add,ha,hb,add_zero]
  mul_mem' := by
    intro a b ha hb; change deriv j (a*b)=0
    rw [deriv_mul,ha,hb,zero_mul,mul_zero,zero_add]
  algebraMap_mem' a := deriv_C j a

namespace RootConstants
variable (B : Subalgebra K (S K))

theorem row (ht : 𝕋 ∈ B) (r : Row) : rowS r ∈ B := by
  induction r with
  | nil => exact B.zero_mem
  | cons a r ih => exact B.add_mem (B.algebraMap_mem (a:K)) (B.mul_mem ht ih)

theorem scaled (ht : 𝕋 ∈ B) (d : ℕ) (r : Row) : rs d r ∈ B :=
  B.mul_mem (B.algebraMap_mem _) (row B ht r)

theorem root (ht : 𝕋 ∈ B) (c : K) (p : Dual) : approxAt c 1 p ∈ B :=
  B.add_mem (scaled B ht 1 p.1) (B.mul_mem (B.algebraMap_mem _) (scaled B ht 1 p.2))

theorem all_roots (ht : 𝕋 ∈ B) (c : K) (p : S K) (hp : p ∈ roots c) : p ∈ B := by
  rw [roots,List.mem_map] at hp
  obtain ⟨r,_,rfl⟩ := hp
  exact root B ht c r

theorem prod_close (l : List (S K)) (h : ∀ a ∈ l, a ∈ B) :
    l.prod ∈ B := by
  induction l with
  | nil => exact B.one_mem
  | cons a l ih => exact B.mul_mem (h a (by simp)) (ih (fun p hp => h p (by simp [hp])))

theorem zip_close (l m : List (S K)) (hl : ∀ a ∈ l, a ∈ B)
    (hm : ∀ a ∈ m, a ∈ B) : ∀ a ∈ List.zipWith (·+·) l m, a ∈ B := by
  induction l generalizing m with
  | nil => simp
  | cons b l ih =>
    cases m with
    | nil => simp
    | cons c m =>
      intro a ha
      simp only [List.zipWith_cons_cons,List.mem_cons] at ha
      rcases ha with rfl|ha
      · exact B.add_mem (hl b (by simp)) (hm c (by simp))
      · exact ih m (fun p hp => hl p (by simp [hp]))
          (fun p hp => hm p (by simp [hp])) a ha

theorem elem_close (l : List (S K)) (h : ∀ a ∈ l, a ∈ B) :
    ∀ a ∈ elemS l, a ∈ B := by
  induction l with
  | nil => simp [elemS]
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun a ha => h a (by simp [ha]))
    unfold elemS
    apply zip_close B
    · intro a ha
      simp only [List.mem_append,List.mem_singleton] at ha
      rcases ha with ha|rfl
      · exact hl _ ha
      · exact B.zero_mem
    · intro a ha
      simp only [List.mem_cons,List.mem_map] at ha
      rcases ha with rfl|⟨a,ha,rfl⟩
      · exact B.zero_mem
      · exact B.mul_mem (B.mul_mem hp hp) (hl _ ha)

theorem P (ht : 𝕋 ∈ B) (c : K) : (P_c c : S K) ∈ B :=
  prod_close B _ (all_roots B ht c)

theorem E (ht : 𝕋 ∈ B) (c : K) (j : ℕ) : (E_c c j : S K) ∈ B := by
  unfold E_c readEntry
  cases h : (elemS (roots c))[j]? with
  | none => exact B.zero_mem
  | some a => exact elem_close B (roots c) (all_roots B ht c) a (List.mem_of_getElem? h)

end RootConstants

theorem deriv_P_ne_t (u : V) (hu : u≠t) (c : K) : deriv u (P_c c) = 0 :=
  RootConstants.P (partialConstants u) (by change deriv u 𝕋 = 0; simp [deriv_X,hu]) c

theorem deriv_E_ne_t (u : V) (hu : u≠t) (c : K) (j : ℕ) : deriv u (E_c c j) = 0 :=
  RootConstants.E (partialConstants u) (by change deriv u 𝕋 = 0; simp [deriv_X,hu]) c j

theorem elemS_head (l : List (S K)) : readEntry 0 (elemS l) 0 = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [elemS]
    have h := readEntry_zip (·+·) (0 : S K) (0 : S K) 0
      (elemS l ++ [0]) (0 :: List.map (a*a*·) (elemS l)) (by simp)
    simp only [zero_add] at h
    rw [readEntry_append (0 : S K) (elemS l) 0,ih] at h
    simpa [readEntry] using h

theorem E0 (c : K) : (E_c c 0 : S K) = 1 := elemS_head (roots c)

theorem deriv_Z_family (c : K) : deriv z (H_c c) = (2 : S K)*(𝕐*ℤz+P_c c) := by
  simp only [H_c,G_c,deriv_mul,deriv_add,Leading.series_deriv_sub,Leading.series_deriv_pow,
    Leading.series_deriv_ofNat z 2,deriv_X,deriv_P_ne_t z (by decide),deriv_E_ne_t z (by decide),reduceCtorEq,
    if_false,if_true,Nat.cast_ofNat,map_ofNat,mul_zero,zero_mul,add_zero,zero_add,sub_zero]
  ring

theorem deriv_Y_family (c : K) : deriv y (H_c c) =
    ℤz^2 + (4 : S K)*𝕐^3 + (-3 : S K)*E_c c 1*𝕐^2 +
      (2 : S K)*E_c c 2*𝕐 + (-1 : S K)*E_c c 3 := by
  have h1 : deriv y (1:S K)=0 := by simpa using deriv_C y (1:K)
  simp only [H_c,G_c,deriv_mul,deriv_add,Leading.series_deriv_sub,Leading.series_deriv_pow,
    h1,Leading.series_deriv_ofNat y 2,deriv_X,deriv_P_ne_t y (by decide),deriv_E_ne_t y (by decide),reduceCtorEq,
    if_false,if_true,Nat.cast_ofNat,map_ofNat,mul_zero,zero_mul,add_zero,zero_add,E0]
  ring


/-- Lower bounds on the actual elementary symmetric coefficients after
evaluation at an arbitrary barred t of order one. -/
theorem elem_eval_order (σ : S K →ₐ[K] O K) (l : List (S K))
    (h : ∀ a ∈ l, 2≤(σ a).order) (j : ℕ) :
    ((4*j:ℕ):ℕ∞) ≤ (σ (readEntry 0 (elemS l) j)).order := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => simp [elemS,readEntry]
    | succ j => simp [elemS,readEntry]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun p hp => h p (by simp [hp]))
    let p := elemS l
    have he : readEntry 0 (elemS (a::l)) j =
        readEntry 0 p j + readEntry 0 (0 :: p.map ((a*a)*·)) j := by
      unfold elemS
      have hv := readEntry_zip (·+·) (0 : S K) (0 : S K) j (p ++ [0])
        (0 :: p.map ((a*a)*·)) (by simp)
      simp only [zero_add] at hv
      rw [readEntry_append (0 : S K) p j] at hv
      exact hv
    rw [he,map_add]
    apply le_trans _ (PowerSeries.min_order_le_order_add _ _)
    apply le_min (hl j)
    cases j with
    | zero => simp [readEntry]
    | succ j =>
      have hh : readEntry 0 (0 :: p.map ((a*a)*·)) (j+1) =
          a*a * readEntry 0 p j := by
        change readEntry 0 (p.map ((a*a)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((a*a)*·) 0 p j
      rw [hh,map_mul,map_mul,PowerSeries.order_mul,PowerSeries.order_mul,
        Nat.mul_succ,ENat.coe_add,add_comm (((4*j:ℕ):ℕ∞))]
      exact add_le_add (add_le_add ha ha) (hl j)

theorem ordered_root_order [CharZero K] (s : O K) (c : K) (hs : s.order=1)
    {p : O K} (hp : p ∈ orderedRoots C₁ s c) : p.order=2 := by
  simp only [orderedRoots,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  all_goals
    exact rootCore_order_one _ _ _ _ _ _ _ hs (by norm_num)

theorem eval_P_order10 [CharZero K] (σ : S K →ₐ[K] O K) (c : K)
    (hs : (σ 𝕋).order=1) : (σ (P_c c)).order=10 := by
  rw [map_P_actual]
  change ((orderedRoots C₁ (σ 𝕋) c).prod).order=10
  simp only [orderedRoots,List.prod_cons,List.prod_nil,mul_one,PowerSeries.order_mul]
  have h1 := ordered_root_order (σ 𝕋) c hs (p := b1 C₁ (σ 𝕋) c) (by simp [orderedRoots])
  have h2 := ordered_root_order (σ 𝕋) c hs (p := b2 C₁ (σ 𝕋) c) (by simp [orderedRoots])
  have h3 := ordered_root_order (σ 𝕋) c hs (p := b3 C₁ (σ 𝕋) c) (by simp [orderedRoots])
  have h4 := ordered_root_order (σ 𝕋) c hs (p := b4 C₁ (σ 𝕋) c) (by simp [orderedRoots])
  have h5 := ordered_root_order (σ 𝕋) c hs (p := b5 C₁ (σ 𝕋) c) (by simp [orderedRoots])
  rw [h1,h2,h3,h4,h5]
  norm_num

theorem eval_E_order_ge [CharZero K] (σ : S K →ₐ[K] O K) (c : K)
    (hs : (σ 𝕋).order=1) (j : ℕ) : ((4*j:ℕ):ℕ∞) ≤ (σ (E_c c j)).order := by
  apply elem_eval_order
  intro a ha
  have h : σ a ∈ orderedRoots C₁ (σ 𝕋) c := by
    change σ a ∈ orderedRoots (algebraMap K (O K)) (σ 𝕋) c
    rw [← map_actual_roots σ c]
    exact List.mem_map_of_mem ha
  exact le_of_eq (ordered_root_order _ _ hs h).symm

theorem scale_order (a : K) (ha : a≠0) (f : O K) : (C₁ a*f).order=f.order := by
  rw [PowerSeries.order_mul,order_zero_of_const_ne (by rwa [PowerSeries.constantCoeff_C]),zero_add]

theorem scaled_product_order_ge (a : K) {A B : O K} {m r j : ℕ}
    (hA : (m:ℕ∞)≤A.order) (hB : B.order=(r:ℕ∞)) :
    ((m+j*r:ℕ):ℕ∞) ≤ (C₁ a*A*B^j).order := by
  rw [PowerSeries.order_mul,PowerSeries.order_mul,PowerSeries.order_pow,hB,nsmul_eq_mul,
    ENat.coe_add,ENat.coe_mul]
  exact add_le_add_right (le_trans hA (le_add_self)) _

theorem order_add_strict {n : ℕ∞} {a b : O K} (ha : n<a.order) (hb : n<b.order) :
    n<(a+b).order := lt_of_lt_of_le (lt_min ha hb) (PowerSeries.min_order_le_order_add _ _)

theorem ord_product_p (a b p : O K) (hp : p.order=10)
    (h : 22≤(a*b+p).order) : (a*b).order=10 := by
  by_contra hn
  have hd : (a*b).order ≠ p.order := by rwa [hp]
  rw [PowerSeries.order_add_of_order_ne _ _ hd,hp] at h
  exact (by norm_num : ¬ (22:ℕ∞)≤10) (h.trans (min_le_right _ _))


/-- Pure one-variable valuation step, applied below to the actual
coefficients, not to independent numbers substituted for them. -/
theorem no_short_y_order [CharZero K] (Y Z P E₁ E₂ E₃ : O K)
    (hP : P.order=10)
    (hE₁ : 4≤E₁.order) (hE₂ : 8≤E₂.order) (hE₃ : 12≤E₃.order)
    (hZ : 22≤(Y*Z+P).order)
    (hY : 22≤(Z^2 + C₁ (4:K)*Y^3 + C₁ (-3:K)*E₁*Y^2 +
      C₁ (2:K)*E₂*Y + C₁ (-1:K)*E₃).order) :
    4≤Y.order := by
  by_contra hn
  have hlt : Y.order<4 := lt_of_not_ge hn
  have hYn : Y≠0 := by intro h; rw [h,PowerSeries.order_zero] at hlt; simp at hlt
  let r := Y.order.toNat
  have hr : (r:ℕ∞)=Y.order := PowerSeries.coe_toNat_order hYn
  have hr4 : r<4 := by
    apply ENat.coe_lt_coe.mp
    rw [hr]
    exact hlt
  have hprod := ord_product_p Y Z P hP hZ
  have hZn : Z≠0 := by intro h; rw [h,mul_zero,PowerSeries.order_zero] at hprod; simp at hprod
  let s := Z.order.toNat
  have hs : (s:ℕ∞)=Z.order := PowerSeries.coe_toNat_order hZn
  have hsum : r+s=10 := by
    apply ENat.coe_inj.mp
    rw [ENat.coe_add,hr,hs,← PowerSeries.order_mul]
    exact hprod
  have hZsq : ((3*r:ℕ):ℕ∞)<(Z^2).order := by
    rw [PowerSeries.order_pow,← hs,nsmul_eq_mul,← ENat.coe_mul,ENat.coe_lt_coe]
    omega
  have h1 : ((3*r:ℕ):ℕ∞)<(C₁ (-3:K)*E₁*Y^2).order := by
    refine lt_of_lt_of_le (ENat.coe_lt_coe.mpr (show 3*r<4+2*r by omega)) ?_
    exact scaled_product_order_ge _ hE₁ hr.symm
  have h2 : ((3*r:ℕ):ℕ∞)<(C₁ (2:K)*E₂*Y).order := by
    refine lt_of_lt_of_le (ENat.coe_lt_coe.mpr (show 3*r<8+1*r by omega)) ?_
    simpa only [pow_one] using
      (scaled_product_order_ge (j := 1) (2:K) hE₂ hr.symm)
  have h3 : ((3*r:ℕ):ℕ∞)<(C₁ (-1:K)*E₃).order := by
    rw [scale_order (-1:K) (by norm_num)]
    exact lt_of_lt_of_le (ENat.coe_lt_coe.mpr (by omega : 3*r<12)) hE₃
  let a := C₁ (4:K)*Y^3
  let q := Z^2 + C₁ (-3:K)*E₁*Y^2 + C₁ (2:K)*E₂*Y + C₁ (-1:K)*E₃
  have ha : a.order=((3*r:ℕ):ℕ∞) := by
    rw [show a = C₁ (4:K)*Y^3 from rfl,scale_order (4:K) (by norm_num),PowerSeries.order_pow,
      ← hr,nsmul_eq_mul,← ENat.coe_mul]
  have hq : ((3*r:ℕ):ℕ∞)<q.order := order_add_strict (order_add_strict (order_add_strict hZsq h1) h2) h3
  have he : 22 ≤ (a+q).order := by
    have hh : a+q = Z^2 + C₁ (4:K)*Y^3 + C₁ (-3:K)*E₁*Y^2 +
        C₁ (2:K)*E₂*Y + C₁ (-1:K)*E₃ := by dsimp only [a,q]; ring
    rw [hh]
    exact hY
  have hne : a.order≠q.order := by rw [ha]; exact ne_of_lt hq
  rw [PowerSeries.order_add_of_order_ne _ _ hne,ha,min_eq_left (le_of_lt hq)] at he
  have hh : 22≤3*r := ENat.coe_le_coe.mp he
  omega

/-- The actual barred Y cannot have order below four once the two
barred section partials are known to vanish to order 22. -/
theorem evaluated_Y_order [CharZero K] (σ : S K →ₐ[K] O K) (c : K)
    (ht : (σ 𝕋).order=1)
    (hy : 22≤(σ (deriv y (H_c c))).order)
    (hz : 22≤(σ (deriv z (H_c c))).order) : 4≤(σ 𝕐).order := by
  rw [deriv_Z_family,map_mul,map_ofNat,map_add,map_mul,← map_ofNat C₁,
    scale_order (2:K) (by norm_num)] at hz
  have hy' : 22≤((σ ℤz)^2 + C₁ (4:K)*(σ 𝕐)^3 + C₁ (-3:K)*σ (E_c c 1)*(σ 𝕐)^2 +
    C₁ (2:K)*σ (E_c c 2)*(σ 𝕐) + C₁ (-1:K)*σ (E_c c 3)).order := by
    simpa only [deriv_Y_family,map_add,map_mul,map_pow,map_neg,map_one,map_ofNat] using hy
  exact no_short_y_order _ _ _ _ _ _ (eval_P_order10 σ c ht) (eval_E_order_ge σ c ht 1)
    (eval_E_order_ge σ c ht 2) (eval_E_order_ge σ c ht 3) hz hy'

/-- Exact finite-jet conclusion: Y's image has no lower-weight terms.
This theorem names exactly the unsupplied Jacobian-cancellation data
and the order of the barred t, instead of assuming the result. -/
theorem Y_weight_four [CharZero K] (φ : S K →ₐ[K] S K) (c c' : K)
    (ht : (singSection c' (φ 𝕋)).order=1)
    (hy : 22≤(singSection c' (φ (deriv y (H_c c)))).order)
    (hz : 22≤(singSection c' (φ (deriv z (H_c c)))).order) : φ 𝕐 ∈ W 4 :=
  section_order_four_implies_weight_four c'
    (evaluated_Y_order ((singSection c').comp φ) c ht hy hz)

end Singular
end HigherReconstruction.D5Contact.Formal

