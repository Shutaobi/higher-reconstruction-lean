import HigherReconstruction.D5FormalTangent
import HigherReconstruction.D5ParityCancellation

/-!
# Extracting the actual Z and X weights from contact

Dec 15 source, §8 lines 4147–4163. No weight preservation of the
substitution is assumed. The two possible lowest terms are extracted
through homogeneous representatives in the actual power-series ring.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace WeightCancellation

open MvPowerSeries (C X)
open V
open Leading (AtWeight SameJet)
open Singular (orderedRoots b1 b2 b3 b4 b5 rootCore)
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

theorem pow_mem {n : ℕ} {f : S K} (hf : f ∈ W n) (m : ℕ) : f^m ∈ W (n*m) := by
  induction m with
  | zero => intro i hi; omega
  | succ m ih => rw [pow_succ,Nat.mul_succ]; exact W_mul ih hf

/-- This estimate depends only on T, not on the behavior of the other
coordinate substitutions or a presumed preservation of W. -/
theorem rootCore_weight {T : S K} (hT : T ∈ W 1) (c : K) (a b d e f : ℤ) :
    rootCore C T c a b d e f ∈ W 2 := by
  unfold rootCore
  exact Ideal.mul_mem_right _ _ (by simpa using pow_mem hT 2)

theorem ordered_root_weight {T : S K} (hT : T ∈ W 1) (c : K)
    {p : S K} (hp : p ∈ orderedRoots C T c) : p ∈ W 2 := by
  simp only [orderedRoots,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  all_goals apply rootCore_weight hT

theorem root_map_weight [CharZero K] (φ : S K →ₐ[K] S K) (c : K)
    (ht : φ 𝕋 ∈ W 1) {a : S K} (ha : a ∈ roots c) : φ a ∈ W 2 := by
  have h : φ a ∈ orderedRoots C (φ 𝕋) c := by
    rw [MvPowerSeries.c_eq_algebraMap,← Singular.map_actual_roots φ c]
    exact List.mem_map_of_mem ha
  exact ordered_root_weight ht c h

theorem list_prod_map_weight (φ : S K →ₐ[K] S K) (l : List (S K)) (h : ∀ a ∈ l, φ a ∈ W 2) :
    φ l.prod ∈ W (2*l.length) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    rw [List.prod_cons,map_mul,List.length_cons,Nat.mul_succ,add_comm]
    exact W_mul (a:=2) (b:=2*l.length) (h a (List.mem_cons_self)) (ih (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem map_P_weight [CharZero K] (φ : S K →ₐ[K] S K) (c : K)
    (ht : φ 𝕋 ∈ W 1) : φ (P_c c) ∈ W 10 := by
  have hv := list_prod_map_weight φ (roots c) (fun a ha => root_map_weight φ c ht ha)
  have hl : (roots (K:=K) c).length = 5 := rfl
  rw [hl] at hv
  exact hv

theorem elem_map_weight (φ : S K →ₐ[K] S K) (l : List (S K))
    (h : ∀ a ∈ l, φ a ∈ W 2) (j : ℕ) :
    φ (readEntry 0 (elemS l) j) ∈ W (4*j) := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => intro i hi; omega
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
    apply Ideal.add_mem _ (hl j)
    cases j with
    | zero => simp [readEntry]
    | succ j =>
      have hh : readEntry 0 (0 :: p.map ((a*a)*·)) (j+1) =
          a*a * readEntry 0 p j := by
        change readEntry 0 (p.map ((a*a)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((a*a)*·) 0 p j
      rw [hh,map_mul,map_mul,Nat.mul_succ,add_comm]
      exact W_mul (W_mul ha ha) (hl j)

theorem map_E_weight [CharZero K] (φ : S K →ₐ[K] S K) (c : K)
    (ht : φ 𝕋 ∈ W 1) (j : ℕ) : φ (E_c c j) ∈ W (4*j) := by
  apply elem_map_weight
  intro a ha
  exact root_map_weight φ c ht ha

theorem map_G_weight [CharZero K] (φ : S K →ₐ[K] S K) (c : K)
    (ht : φ 𝕋 ∈ W 1) (hy : φ 𝕐 ∈ W 4) : φ (G_c c 𝕐) ∈ W 16 := by
  simp only [G_c,map_add,map_sub,map_mul,map_pow]
  refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_) ?_) ?_
  · exact W_mul (map_E_weight φ c ht 0) (pow_mem hy 4)
  · exact W_mul (map_E_weight φ c ht 1) (pow_mem hy 3)
  · exact W_mul (map_E_weight φ c ht 2) (pow_mem hy 2)
  · exact W_mul (map_E_weight φ c ht 3) hy
  · exact map_E_weight φ c ht 4

/-- The two remaining families of terms have the exact lower bounds
used by the source: the linear Z term is ≥10+z, and G is ≥16. -/
theorem remainder_weight [CharZero K] (φ : S K →ₐ[K] S K) (c : K)
    {q : ℕ} (ht : φ 𝕋 ∈ W 1) (hy : φ 𝕐 ∈ W 4) (hz : φ ℤz ∈ W q) :
    φ (H_c c) - ((φ 𝕏)^2 + (φ 𝕐)*(φ ℤz)^2) ∈ W (min (10+q) 16) := by
  have h : φ (H_c c) - ((φ 𝕏)^2 + (φ 𝕐)*(φ ℤz)^2) =
      φ (C (2:K))*(φ ℤz)*φ (P_c c) + φ (G_c c 𝕐) := by
    simp only [H_c,map_add,map_mul,map_pow]
    abel
  rw [h]
  rw [mul_assoc]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (W_anti (min_le_right _ _) (map_G_weight φ c ht hy))
  exact W_anti (by omega : min (10+q) 16≤q+10) (W_mul hz (map_P_weight φ c ht))

theorem H_c_weight16 [CharZero K] (c : K) : (H_c c : S K) ∈ W 16 := by
  have h := Ideal.add_mem _ (W_anti (by decide : 16≤17) (Leading.H_c_weight17 c))
    (Leading.Hstar_atWeight (K:=K)).le
  simpa only [sub_add_cancel] using h

theorem no_low_contact [CharZero K] {u : S K} (hu : IsUnit u) (φ : S K →ₐ[K] S K)
    {c c' : K} (he : u*φ (H_c c) - H_c c' ∈ W 23) : φ (H_c c) ∈ W 16 := by
  have h := Ideal.add_mem _ (W_anti (by decide : 16≤23) he) (H_c_weight16 c')
  rw [sub_add_cancel] at h
  obtain ⟨v,rfl⟩ := hu
  have h := Ideal.mul_mem_left _ (↑v⁻¹ : S K) h
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using h

/-- Lowest forms are true finite multivariate polynomials, not lookup
tables or unrestricted series. -/
def part (n : ℕ) (f : S K) : MvPolynomial V K :=
  ∑ p ∈ Finset.antidiagonal (Leading.CoordinateIdentity.wideBox n), if wt p.1=n then
    MvPolynomial.monomial p.1 (MvPowerSeries.coeff p.1 f) else 0

theorem part_series (n : ℕ) (f : S K) : (part n f : S K) =
    ∑ p ∈ Finset.antidiagonal (Leading.CoordinateIdentity.wideBox n), if wt p.1=n then
      MvPowerSeries.monomial p.1 (MvPowerSeries.coeff p.1 f) else 0 := by
  let F := MvPolynomial.coeToMvPowerSeries.ringHom (σ:=V) (R:=K)
  change F (part n f) = _
  simp only [part,map_sum,apply_ite F,map_zero]
  simp only [F,MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_monomial]

theorem coeff_part (n : ℕ) (f : S K) (i : Exp) :
    MvPowerSeries.coeff i (part n f : S K) =
      if wt i=n then MvPowerSeries.coeff i f else 0 := by
  rw [part_series,map_sum]
  by_cases h : wt i=n
  · rw [if_pos h,← coeff_box (Leading.CoordinateIdentity.wideBox n) f (Leading.CoordinateIdentity.in_wideBox n i (by omega)),
      box,map_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ _
    by_cases he : a=i
    · subst a; rw [if_pos h]
    · rw [MvPowerSeries.coeff_monomial_ne (Ne.symm he)]
      split <;> simp [MvPowerSeries.coeff_monomial_ne (Ne.symm he)]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    rintro ⟨a,b⟩ _
    by_cases he : a=i
    · subst a; simp [h]
    · split <;> simp [MvPowerSeries.coeff_monomial_ne (Ne.symm he)]

theorem part_atWeight (n : ℕ) (f : S K) : AtWeight n (part n f : S K) := by
  intro i hi; rw [coeff_part,if_neg hi]

theorem part_near {n : ℕ} {f : S K} (hf : f ∈ W n) :
    f - (part n f : S K) ∈ W (n+1) := by
  intro i hi
  rw [map_sub,coeff_part]
  by_cases he : wt i=n
  · rw [if_pos he,sub_self]
  · rw [if_neg he,sub_zero]
    exact hf i (by omega)

theorem exists_lowest_form {f : S K} {bound : ℕ} (h : f ∉ W (bound+1)) :
    ∃ n≤bound, ∃ F : MvPolynomial V K, F≠0 ∧ AtWeight n (F:S K) ∧
      SameJet n f (F:S K) := by
  classical
  let H : ∃ n : ℕ, f ∉ W (n+1) := ⟨bound,h⟩
  let n := Nat.find H
  have hn : n≤bound := Nat.find_min' H h
  have hfn : f ∈ W n := by
    rcases n.eq_zero_or_pos with hn0|hnp
    · rw [hn0]; intro i hi; omega
    · have hlt : n-1<n := by omega
      have hs := Nat.find_min H hlt
      rw [show n-1+1=n by omega,not_not] at hs
      exact hs
  have hnear := part_near hfn
  have hF : part n f ≠ 0 := by
    intro h0
    apply Nat.find_spec H
    simpa [h0] using hnear
  exact ⟨n,hn,part n f,hF,part_atWeight n f,SameJet.of_atWeight (part_atWeight n f) hnear⟩

theorem initial_eq_zero {n : ℕ} {f g : S K}
    (h : SameJet n f g) (hg : AtWeight n g) (hf : f ∈ W (n+1)) : g=0 := by
  apply Leading.exact_atWeight hg (fun j _ => map_zero (MvPowerSeries.coeff j))
  simpa only [sub_zero,sub_sub_cancel] using Ideal.sub_mem _ hf h.near

def yForm (A B : K) : S K := C A * 𝕐 + C B * 𝕋^4

theorem yForm_weight (A B : K) : AtWeight 4 (yForm A B) :=
  (Leading.var_y_weight.scale A).add ((Leading.var_t_weight.pow 4).scale B)

theorem poly_square_ne {P : MvPolynomial V K} (hP : P≠0) : (P : S K)^2 ≠ 0 := by
  intro h
  exact pow_ne_zero 2 hP ((MvPolynomial.coe_injective V K) (by simpa using h))

theorem yForm_square_ne {A B : K} (hA : A≠0) {Z : MvPolynomial V K} (hZ : Z≠0) :
    yForm A B*(Z:S K)^2 ≠ 0 := by
  simpa [yForm] using ParityCancellation.no_square_cancel_series (P:=0) (B:=B) hA hZ

/-- With the true initial forms, the only possible lowest-weight
cancellation is the forbidden square/non-square identity. -/
theorem weights_of_initials [CharZero K] {u : S K} (hu : IsUnit u)
    (φ : S K →ₐ[K] S K) {c c' A B : K} (hA : A≠0) (ht : φ 𝕋 ∈ W 1)
    (hy : φ 𝕐 - yForm A B ∈ W 5) {p q : ℕ} (hp : p≤8) (hq : q≤6)
    {P Z : MvPolynomial V K} (hP : P≠0) (hZ : Z≠0)
    (hPw : AtWeight p (P:S K)) (hZw : AtWeight q (Z:S K))
    (hx : SameJet p (φ 𝕏) (P:S K)) (hz : SameJet q (φ ℤz) (Z:S K))
    (he : u*φ (H_c c) - H_c c' ∈ W 23) : p=8 ∧ q=6 := by
  by_contra hne
  have hY := SameJet.of_atWeight (yForm_weight A B) hy
  have hp2 : SameJet (2*p) ((φ 𝕏)^2) ((P:S K)^2) := by simpa [Nat.mul_comm] using hx.pow 2
  have hz2 : SameJet (4+2*q) (φ 𝕐*(φ ℤz)^2) (yForm A B*(Z:S K)^2) := by
    simpa [Nat.mul_comm] using hY.mul (hz.pow 2)
  have hpw : AtWeight (2*p) ((P:S K)^2) := by simpa [Nat.mul_comm] using hPw.pow 2
  have hzw : AtWeight (4+2*q) (yForm A B*(Z:S K)^2) := by
    simpa [Nat.mul_comm] using (yForm_weight A B).mul (hZw.pow 2)
  let n := min (2*p) (4+2*q)
  have hn16 : n+1≤16 := by dsimp [n]; omega
  have hn10 : n+1≤10+q := by dsimp [n]; omega
  have herr := W_anti (show n+1≤min (10+q) 16 from le_min hn10 hn16)
    (remainder_weight φ c ht hY.low₁ hz.low₁)
  have hsum : ((φ 𝕏)^2 + φ 𝕐*(φ ℤz)^2) ∈ W (n+1) := by
    simpa only [sub_sub_cancel] using
      Ideal.sub_mem _ (W_anti hn16 (no_low_contact hu φ he)) herr
  rcases lt_trichotomy (2*p) (4+2*q) with hlt|heq|hlt
  · have hpn : n=2*p := min_eq_left hlt.le
    rw [hpn] at hsum
    have hw : (φ 𝕏)^2 ∈ W (2*p+1) := by
      simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hsum
        (W_anti (by omega : 2*p+1≤4+2*q) hz2.low₁)
    exact poly_square_ne hP (initial_eq_zero hp2 hpw hw)
  · have hpn : n=2*p := min_eq_left heq.le
    rw [hpn] at hsum
    rw [← heq] at hz2 hzw
    exact ParityCancellation.no_square_cancel_series hA hZ
      (initial_eq_zero (hp2.add hz2) (hpw.add hzw) hsum)
  · have hqn : n=4+2*q := min_eq_right hlt.le
    rw [hqn] at hsum
    have hw : φ 𝕐*(φ ℤz)^2 ∈ W (4+2*q+1) := by
      simpa only [add_sub_cancel_left] using Ideal.sub_mem _ hsum
        (W_anti (by omega : 4+2*q+1≤2*p) hp2.low₁)
    exact yForm_square_ne hA hZ (initial_eq_zero hz2 hzw hw)

/-- The source's upper bounds can be stated as two non-memberships.
The actual lowest polynomials are then constructed internally. -/
theorem coordinate_weights_of_contact [CharZero K] {u : S K} (hu : IsUnit u)
    (φ : S K →ₐ[K] S K) {c c' A B : K} (hA : A≠0) (ht : φ 𝕋 ∈ W 1)
    (hy : φ 𝕐 - yForm A B ∈ W 5) (hz : φ ℤz ∉ W 7) (hx : φ 𝕏 ∉ W 9)
    (he : u*φ (H_c c) - H_c c' ∈ (Singular.ordinary K)^23) :
    φ ℤz ∈ W 6 ∧ φ 𝕏 ∈ W 8 := by
  obtain ⟨p,hp,P,hP,hPw,hpx⟩ := exists_lowest_form hx
  obtain ⟨q,hq,Z,hZ,hZw,hqz⟩ := exists_lowest_form hz
  obtain ⟨rfl,rfl⟩ := weights_of_initials hu φ hA ht hy hp hq hP hZ hPw hZw hpx hqz
    (Singular.ordinary_pow_le_weight 23 he)
  exact ⟨hqz.low₁,hpx.low₁⟩

theorem wt_four_cases (i : Exp) (h : wt i=4) :
    i=Finsupp.single y 1 ∨ i=Finsupp.single t 4 := by
  simp only [wt,weight,readExp] at h
  have hz : i z=0 := by omega
  have hx : i x=0 := by omega
  rw [hz,hx] at h
  have hy : i y=0 ∨ i y=1 := by omega
  rcases hy with hy|hy
  · have ht : i t=4 := by omega
    right; ext v; cases v <;> simp [ht,hy,hz,hx]
  · have ht : i t=0 := by omega
    left; ext v; cases v <;> simp [ht,hy,hz,hx]

theorem yForm_actual {f : S K} (hf : f ∈ W 4) :
    f-yForm (MvPowerSeries.coeff (Finsupp.single y 1) f)
      (MvPowerSeries.coeff (Finsupp.single t 4) f) ∈ W 5 := by
  intro i hi
  rw [map_sub,sub_eq_zero]
  let a := MvPowerSeries.coeff (Finsupp.single y 1) f
  let b := MvPowerSeries.coeff (Finsupp.single t 4) f
  change MvPowerSeries.coeff i f = MvPowerSeries.coeff i (yForm a b)
  by_cases h : wt i=4
  · rcases wt_four_cases i h with rfl|rfl
    · have he : Finsupp.single y (1:ℕ) ≠ Finsupp.single t 4 := by simp [Finsupp.single_eq_single_iff]
      simp only [yForm,map_add,MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X_pow,
        MvPowerSeries.coeff_X,if_true,he,if_false,mul_one,mul_zero,add_zero,a]
    · have he : Finsupp.single t (4:ℕ) ≠ Finsupp.single y 1 := by simp [Finsupp.single_eq_single_iff]
      simp only [yForm,map_add,MvPowerSeries.coeff_C_mul,MvPowerSeries.coeff_X_pow,
        MvPowerSeries.coeff_X,if_true,he,if_false,mul_one,mul_zero,zero_add,b]
  · exact (hf i (by omega)).trans ((yForm_weight a b) i h).symm

theorem t_weight_of_constant_zero {f : S K} (hf : MvPowerSeries.constantCoeff f=0) :
    f ∈ W 1 := by
  intro i hi
  have he : i=0 := by
    simp only [wt,weight,readExp] at hi
    ext v; cases v <;> simp only [Finsupp.zero_apply] <;> omega
  rw [he,MvPowerSeries.coeff_zero_eq_constantCoeff,hf]

theorem not_above_coordinate_weight (φ : S K →ₐ[K] S K) (j : V)
    (h : Singular.linearJet φ j j ≠ 0) : φ (X j) ∉ W (Singular.fundamentalWeight j+1) := by
  intro hj
  apply h
  apply hj
  rw [← Singular.weight_spec,Finsupp.weight_single,one_nsmul]
  exact Nat.lt_succ_self _

/-- Together with the independently checked singular-section Y bound,
the parity argument yields actual filtration preservation from just
the remaining nonzero ordinary diagonal coefficients. -/
theorem preserves_of_contact_with_diagonal [CharZero K] {u : S K} (hu : IsUnit u)
    (a b : V → S K) (ha : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (hb : ∀ j, MvPowerSeries.constantCoeff (b j)=0)
    (hinv : ∀ j, Singular.subAt b hb (Singular.subAt a ha (X j)) = X j)
    (hd : ∀ j, Singular.linearJet (Singular.subAt a ha) j j ≠ 0) {c c' : K}
    (he : u*Singular.subAt a ha (H_c c)-H_c c' ∈ (Singular.ordinary K)^23) :
    Leading.Preserves (Singular.subAt a ha) := by
  let φ := Singular.subAt a ha
  have ht : φ 𝕋 ∈ W 1 := by
    apply t_weight_of_constant_zero
    change MvPowerSeries.constantCoeff (Singular.subAt a ha 𝕋)=0
    rw [Singular.subAt_X]
    exact ha t
  have hy := Singular.Y_weight_four_of_inverse hu a b ha hb hinv (hd t) he
  have hz : φ ℤz ∉ W 7 := not_above_coordinate_weight φ z (hd z)
  have hx : φ 𝕏 ∉ W 9 := not_above_coordinate_weight φ x (hd x)
  obtain ⟨hZ,hX⟩ := coordinate_weights_of_contact hu φ (hd y) ht (yForm_actual hy) hz hx he
  apply Singular.preserves_of_coordinate_weights
  intro j
  rw [← Singular.subAt_X a ha j]
  cases j
  · exact ht
  · exact hy
  · exact hZ
  · exact hX

end WeightCancellation
end HigherReconstruction.D5Contact.Formal

