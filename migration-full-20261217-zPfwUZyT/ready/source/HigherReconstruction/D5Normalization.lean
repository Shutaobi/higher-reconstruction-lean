import HigherReconstruction.D5Rescaling

/-!
# From normalized leading coordinates to the full contact operator

For the final sentence of lines 4195–4197 in the December 15 manuscript.
Filtration preservation is an input, but strict raising of the weight
by g−1 is derived for **arbitrary complete formal series**. Finite box
truncations are justified coefficient by coefficient.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Leading

open MvPowerSeries (C X monomial)
open V
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

/-- Merely preserve each W≥j; identity on its associated graded is not
part of this hypothesis. -/
def Preserves (φ : S K →ₐ[K] S K) : Prop :=
  ∀ (j : ℕ) (f : S K), f ∈ W j → φ f ∈ W j

/-- Identity on four leading coordinates, rather than on all series. -/
structure CoordinateIdentity (φ : S K →ₐ[K] S K) : Prop where
  t_step : φ 𝕋-𝕋 ∈ W 2
  y_step : φ 𝕐-𝕐 ∈ W 5
  z_step : φ ℤz-ℤz ∈ W 7
  x_step : φ 𝕏-𝕏 ∈ W 9

namespace CoordinateIdentity
variable {φ : S K →ₐ[K] S K}

theorem monomial (h : CoordinateIdentity φ) (i : Exp) (a : K) :
    SameJet (wt i) (φ (monomial i a)) (monomial i a) := by
  let j := readExp i
  have ht := (SameJet.of_atWeight var_t_weight h.t_step).pow j.t
  have hy := (SameJet.of_atWeight var_y_weight h.y_step).pow j.y
  have hz := (SameJet.of_atWeight var_z_weight h.z_step).pow j.z
  have hx := (SameJet.of_atWeight var_x_weight h.x_step).pow j.x
  have hCa : φ (C a) = C a := φ.commutes a
  have hc : SameJet 0 (φ (C a)) (C a) := by rw [hCa]; exact SameJet.const _
  have hh := ht.mul (hy.mul (hz.mul (hx.mul hc)))
  rw [← exponent_read i,monomial_factor]
  simp only [map_mul,map_pow]
  have hwt : wt i = 1*j.t+(4*j.y+(6*j.z+(8*j.x+0))) := by simp [j,wt,weight]; omega
  rw [exponent_read,hwt]
  exact hh

theorem on_box (h : CoordinateIdentity φ) (m : Exp) {n : ℕ} {f : S K} (hf : f ∈ W n) :
    φ (box m f) - box m f ∈ W (n+1) := by
  rw [box,map_sum,← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  rintro ⟨i,j⟩ hij
  by_cases hi : wt i < n
  · have hcoeff := hf i hi
    simp [hcoeff]
  · exact W_anti (by omega : n+1 ≤ wt i+1)
      (h.monomial i (MvPowerSeries.coeff i f)).near

def wideBox (n : ℕ) : Exp := exponent ⟨n,n,n,n⟩

theorem in_wideBox (n : ℕ) (i : Exp) (hi : wt i < n+1) : i ≤ wideBox n := by
  rw [Finsupp.le_def]
  intro u
  simp only [wt,weight,readExp] at hi
  cases u <;> simp [wideBox,exponent] <;> omega

/-- Finite truncation is valid against any coefficient of weight ≤n. -/
theorem box_error (n : ℕ) (f : S K) : f - box (wideBox n) f ∈ W (n+1) := by
  intro i hi
  rw [map_sub,coeff_box _ _ (in_wideBox n i hi),sub_self]

/-- Identity on coordinates extends to identity on the associated
graded of the entire complete algebra under the preservation hypothesis. -/
theorem rises (h : CoordinateIdentity φ) (hW : Preserves φ)
    {n : ℕ} {f : S K} (hf : f ∈ W n) : φ f - f ∈ W (n+1) := by
  let b := box (wideBox n) f
  have hb : φ b - b ∈ W (n+1) := h.on_box _ hf
  have he : f-b ∈ W (n+1) := box_error n f
  have hd : φ (f-b) ∈ W (n+1) := hW _ _ he
  have ha : φ f-f = (φ b-b)+(φ (f-b)-(f-b)) := by rw [map_sub]; ring
  rw [ha]
  exact Ideal.add_mem _ hb (Ideal.sub_mem _ hd he)

theorem normalized (h : CoordinateIdentity φ) (hW : Preserves φ)
    {u : S K} (hu : IsUnit u) (h₁ : u-1 ∈ W 1) : Normalized u φ where
  unit := hu
  higher := by
    intro n f hf
    have hd : (u-1)*φ f ∈ W (n+1) :=
      W_anti (by omega : n+1 ≤ 1+n) (W_mul (a := 1) (b := n) h₁ (hW _ _ hf))
    have he : u*φ f-f = (u-1)*φ f+(φ f-f) := by ring
    rw [he]
    exact Ideal.add_mem _ hd (h.rises hW hf)

end CoordinateIdentity


/-- Coefficientwise reflection is defined on the complete ring, not
just a polynomial substitution. -/
def reflectFun (f : S K) : S K :=
  fun i => (-1 : K)^(i x) * MvPowerSeries.coeff i f

theorem coeff_reflectFun (i : Exp) (f : S K) :
    MvPowerSeries.coeff i (reflectFun f) = (-1 : K)^(i x) * MvPowerSeries.coeff i f := rfl

def reflection : S K →ₐ[K] S K where
  toFun := reflectFun
  map_one' := by
    ext i
    rw [coeff_reflectFun]
    by_cases hi : i=0 <;> simp [hi,MvPowerSeries.coeff_one]
  map_zero' := by ext i; simp [coeff_reflectFun]
  map_add' := by
    intro f g; ext i
    rw [coeff_reflectFun,map_add,map_add,coeff_reflectFun,coeff_reflectFun,mul_add]
  map_mul' := by
    intro f g; ext i
    rw [coeff_reflectFun,MvPowerSeries.coeff_mul,Finset.mul_sum,MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ hab
    have he : a+b=i := Finset.mem_antidiagonal.mp hab
    rw [← he,Finsupp.add_apply,pow_add,coeff_reflectFun,coeff_reflectFun]
    ring
  commutes' := by
    intro a
    change reflectFun (C a) = C a
    ext i; by_cases hi : i=0 <;> simp [coeff_reflectFun,hi,MvPowerSeries.coeff_C]

theorem coeff_reflection (i : Exp) (f : S K) :
    MvPowerSeries.coeff i (reflection f) = (-1 : K)^(i x) * MvPowerSeries.coeff i f := rfl

theorem reflection_involutive : Function.Involutive (reflection (K := K)) := by
  intro f; ext j
  rw [coeff_reflection,coeff_reflection,← mul_assoc,← mul_pow]
  simp

theorem reflection_preserves : Preserves (reflection (K := K)) := by
  intro n f hf i hi
  rw [coeff_reflection,hf i hi,mul_zero]

theorem reflection_X (v : V) :
    reflection (X v : S K) = if v=x then -(X v) else X v := by
  by_cases hv : v=x
  · subst v
    rw [if_pos rfl]
    ext i
    by_cases hi : i=Finsupp.single x 1
    · subst i; simp [coeff_reflection]
    · simp [coeff_reflection,MvPowerSeries.coeff_X,hi]
  · rw [if_neg hv]
    ext i
    by_cases hi : i=Finsupp.single v 1
    · subst i; simp [coeff_reflection,hv]
    · simp [coeff_reflection,MvPowerSeries.coeff_X,hi]

theorem reflection_T : reflection 𝕋 = 𝕋 := by rw [reflection_X]; rfl
theorem reflection_Y : reflection 𝕐 = 𝕐 := by rw [reflection_X]; rfl
theorem reflection_Z : reflection ℤz = ℤz := by rw [reflection_X]; rfl
theorem reflection_x : reflection 𝕏 = -𝕏 := by rw [reflection_X]; rfl

theorem reflection_C (a : K) : (reflection (C a) : S K) = C a := reflection.commutes a

theorem reflection_rowS (r : Row) : reflection (rowS r : S K) = rowS r := by
  induction r with
  | nil => simp [rowS]
  | cons a r ih =>
    simp only [rowS,map_add,map_mul,reflection_C,reflection_T,ih]

theorem reflection_rs (d : ℕ) (r : Row) : reflection (rs d r : S K) = rs d r := by
  simp only [rs,map_mul,reflection_C,reflection_rowS]

theorem reflection_arc (c : K) (p : Dual) : reflection (approxAt c 1 p) = approxAt c 1 p := by
  simp only [approxAt,epsilon,map_add,map_mul,reflection_C,reflection_rs]

theorem reflection_roots (c : K) : (roots c).map (reflection (K := K)) = roots c := by
  rw [roots,List.map_map]
  exact List.map_congr_left (fun p _ => reflection_arc c p)

theorem reflection_P (c : K) : reflection (P_c c) = P_c c := by
  rw [P_c,map_list_prod,reflection_roots]

theorem map_elemS (f : S K →+* S K) (l : List (S K)) :
    (elemS l).map f = elemS (l.map f) := by
  induction l with
  | nil => simp [elemS]
  | cons a l ih =>
    simp only [elemS,List.map_cons,List.map_zipWith,map_add]
    have he :
        List.zipWith (fun i j => f i + f j) (elemS l ++ [0])
          (0 :: List.map (fun x => a*a*x) (elemS l)) =
        List.zipWith (·+·) ((elemS l ++ [0]).map f)
          ((0 :: List.map (fun x => a*a*x) (elemS l)).map f) := by rw [List.zipWith_map]
    rw [he]
    simp only [List.map_append,List.map_cons,List.map_nil,map_zero,List.map_map]
    have hl :
        List.map (⇑f ∘ fun x => a*a*x) (elemS l) =
          List.map (fun x => f a * f a * x) ((elemS l).map f) := by
      rw [List.map_map]
      exact List.map_congr_left (by intro x _; simp)
    rw [hl,ih]

theorem reflection_E (c : K) (j : ℕ) : reflection (E_c c j) = E_c c j := by
  change reflection.toRingHom (readEntry 0 (elemS (roots c)) j) = _
  rw [← readEntry_map reflection.toRingHom, map_zero, map_elemS]
  have hm : List.map reflection.toRingHom (roots c) = roots c := reflection_roots c
  rw [hm]; rfl

/-- The reflection preserves exactly the actual source family, not
just H*, the linear variation, or the equation truncated by weight. -/
theorem reflection_H_c (c : K) : reflection (H_c c) = H_c c := by
  simp only [H_c,G_c,map_add,map_sub,map_mul,map_pow,reflection_P,reflection_E,reflection_x,
    reflection_Y,reflection_Z,reflection_C,neg_sq]


/-- After the actual scale comparison, either the given substitution
or its source-side X-reflection gives an honest normalized operator.
The choice fixes its value on every equation of the family. -/
theorem filtered_normalizer [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) (hl : LeadingInput p u φ) (hW : Preserves φ)
    {c c' : K} (he : u*φ (H_c c)-H_c c' ∈ W 23) :
    ∃ ψ : S K →ₐ[K] S K, Normalized u ψ ∧ ∀ b : K, ψ (H_c b) = φ (H_c b) := by
  obtain ⟨r,hLam⟩ := lam_one_of_contact hl (hW 17) (hW 18)
    (W_anti (by decide : 18≤23) he)
  have dj := DiagInput.of_rigid hl r
  have hA : p.a=1 := by simpa only [hLam,one_pow] using r.a
  have hC : p.c=1 := by simpa only [hLam,one_pow] using r.c
  have hU : p.u=1 := by simpa only [hLam,inv_one,one_pow] using r.u
  have hunit : u-1∈W 1 := by simpa only [hU,map_one] using dj.u_jet
  have ht : φ 𝕋-𝕋∈W 2 := by simpa only [leadT,hLam,map_one,one_mul] using dj.tj.near
  have hy : φ 𝕐-𝕐∈W 5 := by simpa only [leadY,hA,map_one,one_mul] using dj.yj.near
  have hz : φ ℤz-ℤz∈W 7 := by simpa only [leadZ,hC,map_one,one_mul] using dj.zj.near
  rcases r.d with hd|hd
  · have hx : φ 𝕏-𝕏∈W 9 := by simpa only [leadX,hd,hLam,one_pow,map_one,one_mul] using dj.xj.near
    exact ⟨φ,(⟨ht,hy,hz,hx⟩ : CoordinateIdentity φ).normalized hW hu hunit,fun _ => rfl⟩
  · let ψ := φ.comp (reflection (K := K))
    have hwψ : Preserves ψ := by
      intro j f hf
      exact hW j _ (reflection_preserves j f hf)
    have hx₀ : φ 𝕏+𝕏∈W 9 := by
      simpa only [leadX,hd,hLam,one_pow,map_neg,map_one,neg_mul,one_mul,sub_neg_eq_add] using dj.xj.near
    have hcoord : CoordinateIdentity ψ := by
      constructor
      · change φ (reflection 𝕋)-𝕋 ∈ W 2
        rwa [reflection_T]
      · change φ (reflection 𝕐)-𝕐 ∈ W 5
        rwa [reflection_Y]
      · change φ (reflection ℤz)-ℤz ∈ W 7
        rwa [reflection_Z]
      · change φ (reflection 𝕏)-𝕏 ∈ W 9
        rw [reflection_x,map_neg]
        have hh : -φ 𝕏 - 𝕏 = 0-(φ 𝕏+𝕏) := by ring
        rw [hh]
        exact Ideal.sub_mem _ (Ideal.zero_mem _) hx₀
    refine ⟨ψ,hcoord.normalized hwψ hu hunit,?_⟩
    intro b
    change φ (reflection (H_c b)) = φ (H_c b)
    rw [reflection_H_c]

/-- The parameter comparison in the original family, conditional only
on the earlier weight-preserving triangular leading data of the contact
substitution. The ordinary-to-weighted passage is not assumed proven. -/
theorem distinguish_filtered [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (hu : IsUnit u) (hl : LeadingInput p u φ) (hW : Preserves φ)
    {c c' : K} (he : u*φ (H_c c)-H_c c' ∈ W 23) : c=c' := by
  obtain ⟨ψ,hψ,h⟩ := filtered_normalizer hu hl hW he
  exact family_distinguish hψ (by rw [h]; exact he)

end Leading
end HigherReconstruction.D5Contact.Formal

