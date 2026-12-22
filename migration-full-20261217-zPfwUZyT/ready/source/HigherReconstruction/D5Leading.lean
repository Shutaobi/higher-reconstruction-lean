import HigherReconstruction.D5FamilyTaylor
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Rigidity of the triangular leading operator

Source: Dec 15 manuscript, lines 4167–4188. The weight-16 equation is
tested at actual values of the four variables, including the tests
which kill the possible off-diagonal terms. No conclusion about
weight preservation of an arbitrary substitution is built in.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Leading
open V

/-- The actual weight-16 polynomial; linked to the earlier Hstar below. -/
def initialForm {A : Type*} [CommRing A] (t y z x : A) : A :=
  x^2 + y*z^2 + y^4 - 31*y^3*t^4 + 303*y^2*t^8 -
    1093*y*t^12 - 48*z*t^10 + 1396*t^16

/-- All allowed homogeneous shifts of weights four, six, and eight. -/
structure Data (A : Type*) where
  lam : A
  a : A
  b : A
  c : A
  d : A
  u : A
  r₀ : A
  r₁ : A
  s₀ : A
  s₁ : A
  s₂ : A
  s₃ : A

namespace Data
variable {A : Type*} [CommRing A]

def yimage (p : Data A) (t y : A) := p.a*y + p.b*t^4
def ztail (p : Data A) (t y : A) := p.r₀*t^6 + p.r₁*t^2*y
def xtail (p : Data A) (t y z : A) :=
  p.s₀*t^8 + p.s₁*t^4*y + p.s₂*y^2 + p.s₃*t^2*z

def pullback (p : Data A) (t y z x : A) :=
  p.u * initialForm (p.lam*t) (p.yimage t y) (p.c*z + p.ztail t y) (p.d*x + p.xtail t y z)

def map {B : Type*} (p : Data A) (f : A → B) : Data B :=
  ⟨f p.lam, f p.a, f p.b, f p.c, f p.d, f p.u,
    f p.r₀, f p.r₁, f p.s₀, f p.s₁, f p.s₂, f p.s₃⟩

end Data

theorem map_initialForm {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (t y z x : A) :
    f (initialForm t y z x) = initialForm (f t) (f y) (f z) (f x) := by
  simp [initialForm,map_ofNat]

theorem map_pullback {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (p : Data A) (t y z x : A) :
    f (p.pullback t y z x) = (p.map f).pullback (f t) (f y) (f z) (f x) := by
  simp [Data.pullback,Data.map,Data.yimage,Data.ztail,Data.xtail,map_initialForm]

variable {K : Type*} [Field K]

/-- The conclusion on the *graded* operator, before the weight-17 test. -/
structure Rigid (p : Data K) : Prop where
  b : p.b = 0
  r₀ : p.r₀ = 0
  r₁ : p.r₁ = 0
  s₀ : p.s₀ = 0
  s₁ : p.s₁ = 0
  s₂ : p.s₂ = 0
  s₃ : p.s₃ = 0
  lam_ne : p.lam ≠ 0
  a : p.a = p.lam^4
  c : p.c = p.lam^6
  d : p.d = p.lam^8 ∨ p.d = -p.lam^8
  u : p.u = (p.lam⁻¹)^16

theorem rigid_of_function [CharZero K] {p : Data K}
    (he : ∀ t y z x : K, p.pullback t y z x = initialForm t y z x) : Rigid p := by
  have hd2 : p.u*p.d^2=1 := by
    simpa [Data.pullback,Data.yimage,Data.ztail,Data.xtail,initialForm] using he 0 0 0 1
  have hu : p.u ≠ 0 := by intro h; simp [h] at hd2
  have hd : p.d ≠ 0 := by intro h; simp [h] at hd2
  have ht (t y z : K) : p.xtail t y z = 0 := by
    have h1 := he t y z 1
    have hm := he t y z (-1)
    simp only [Data.pullback,initialForm] at h1 hm
    have h : 4*p.u*p.d*p.xtail t y z=0 := by linear_combination h1 - hm
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hu) hd)
  have hs₀ : p.s₀=0 := by simpa [Data.xtail] using ht 1 0 0
  have hs₂ : p.s₂=0 := by simpa [Data.xtail] using ht 0 1 0
  have hs₁ : p.s₁=0 := by simpa [Data.xtail,hs₀,hs₂] using ht 1 1 0
  have hs₃ : p.s₃=0 := by simpa [Data.xtail,hs₀] using ht 1 0 1

  have he' (t y z : K) : p.u * initialForm (p.lam*t) (p.yimage t y) (p.c*z + p.ztail t y) 0 =
      initialForm t y z 0 := by
    simpa only [Data.pullback,mul_zero,ht,zero_add] using he t y z 0
  have hz2 (t y : K) : p.u * p.yimage t y * p.c^2 = y := by
    have h1 := he' t y 1
    have hm := he' t y (-1)
    have h0 := he' t y 0
    simp only [initialForm] at h1 hm h0
    linear_combination (h1+hm-2*h0)/2
  have hac : p.u*p.a*p.c^2=1 := by simpa [Data.yimage] using hz2 0 1
  have ha : p.a ≠ 0 := by intro h; simp [h] at hac
  have hc : p.c ≠ 0 := by intro h; simp [h] at hac
  have hb : p.b=0 := by
    have hi : p.u*p.b*p.c^2=0 := by simpa [Data.yimage] using hz2 1 0
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp hi).resolve_right (pow_ne_zero _ hc))).resolve_left hu)
  have hz1 (t y : K) : 4*p.u*p.a*y*p.c*p.ztail t y - 96*p.u*p.c*(p.lam*t)^10 = -96*t^10 := by
    have h1 := he' t y 1
    have hm := he' t y (-1)
    simp only [initialForm,Data.yimage,hb,zero_mul,add_zero] at h1 hm
    linear_combination h1 - hm
  have hclam : p.u*p.c*p.lam^10=1 := by
    have hi := hz1 1 0
    linear_combination hi / (-96)
  have hl : p.lam ≠ 0 := by intro h; simp [h] at hclam
  have hr (y : K) (hy : y ≠ 0) : p.ztail 1 y = 0 := by
    have hi := hz1 1 y
    have hh : 4*p.u*p.a*y*p.c*p.ztail 1 y=0 := by linear_combination hi + 96*hclam
    exact (mul_eq_zero.mp hh).resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) ha) hy) hc)
  have hr₀ : p.r₀=0 := by
    have hp := hr 1 (by norm_num)
    have hm := hr (-1) (by norm_num)
    simp only [Data.ztail,one_pow,mul_one] at hp hm
    linear_combination (hp+hm)/2
  have hr₁ : p.r₁=0 := by simpa [Data.ztail,hr₀] using hr 1 (by norm_num)
  have ha4 : p.u*p.a^4=1 := by
    simpa [initialForm,Data.yimage,Data.ztail,hr₀,hr₁,hb] using he' 0 1 0
  have htest (y : K) : p.u * initialForm p.lam (p.a*y) 0 0 = initialForm 1 y 0 0 := by
    simpa [Data.yimage,Data.ztail,hb,hr₀,hr₁] using he' 1 y 0
  have halam : p.u*p.a^3*p.lam^4=1 := by
    have h1 := htest 1
    have hm := htest (-1)
    have h2 := htest 2
    have hn := htest (-2)
    simp only [initialForm] at h1 hm h2 hn
    linear_combination (h2-hn-2*(h1-hm))/(-372)

  have hA : p.a=p.lam^4 := by
    apply mul_left_cancel₀ (mul_ne_zero hu (pow_ne_zero 3 ha))
    linear_combination ha4 - halam
  have hUlam : p.u*p.lam^16=1 := by rw [hA] at ha4; convert ha4 using 1; ring
  have hC : p.c=p.lam^6 := by
    apply mul_left_cancel₀ (mul_ne_zero hu (pow_ne_zero 10 hl))
    linear_combination hclam - hUlam
  have hD : p.d^2 = (p.lam^8)^2 := by
    apply mul_left_cancel₀ hu
    linear_combination hd2 - hUlam
  have hU : p.u = p.lam⁻¹^16 := by
    apply mul_right_cancel₀ (pow_ne_zero 16 hl)
    rw [hUlam,← mul_pow,inv_mul_cancel₀ hl,one_pow]
  exact ⟨hb,hr₀,hr₁,hs₀,hs₁,hs₂,hs₃,hl,hA,hC,eq_or_eq_neg_of_sq_eq_sq _ _ hD,hU⟩


open MvPowerSeries (C X)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

def h16 : Poly :=
  [(⟨0,0,0,2⟩,1),(⟨0,1,2,0⟩,1),(⟨0,4,0,0⟩,1),
   (⟨4,3,0,0⟩,-31),(⟨8,2,0,0⟩,303),(⟨12,1,0,0⟩,-1093),
   (⟨10,0,1,0⟩,-48),(⟨16,0,0,0⟩,1396)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem initial_check :
    zeroTest (collect (initial ++ shift origin (-(N^8)) h16)) = true := by decide +kernel

theorem native_h16 : (native h16 : S K) = initialForm 𝕋 𝕐 ℤz 𝕏 := by
  simp only [h16,native,mono_factor_coords,Int.cast_one,Int.cast_neg,Int.cast_ofNat,
    map_neg,map_one,pow_zero,pow_one,one_mul,mul_one,add_zero,initialForm]
  -- constants written as C 31 agree with numerals, since C is a ring hom.
  simp only [map_ofNat]
  ring

theorem Hstar_form [CharZero K] : (Hstar : S K) = initialForm 𝕋 𝕐 ℤz 𝕏 := by
  have hN : (N : K) ≠ 0 := by norm_num [N]
  have h := native_zero (K := K) initial_check
  rw [native_append,native_scale] at h
  simp only [Int.cast_neg,Int.cast_pow,map_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero] at h
  rw [Hstar,normal,h,← mul_assoc,← map_mul,← mul_pow,inv_mul_cancel₀ hN,one_pow,map_one,
      one_mul,native_h16]

/-- The actual formal-series polynomial to which the graded substitution sends H*. -/
def seriesImage (p : Data K) : S K := (p.map C).pullback 𝕋 𝕐 ℤz 𝕏

theorem rigid_of_series [CharZero K] {p : Data K} (he : seriesImage p = Hstar) : Rigid p := by
  let g : MvPolynomial V K →+* S K := MvPolynomial.coeToMvPowerSeries.ringHom
  let pM : Data (MvPolynomial V K) := p.map MvPolynomial.C
  let uM := pM.pullback (MvPolynomial.X t) (MvPolynomial.X y) (MvPolynomial.X z) (MvPolynomial.X x)
  let vM : MvPolynomial V K := initialForm (MvPolynomial.X t) (MvPolynomial.X y) (MvPolynomial.X z) (MvPolynomial.X x)
  have h1 : g uM = seriesImage p := by
    unfold uM
    rw [map_pullback]
    simp only [pM, Data.map, g, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
      MvPolynomial.coe_X, MvPolynomial.coe_C, seriesImage]
  have h2 : g vM = Hstar := by
    unfold vM
    rw [map_initialForm,Hstar_form]
    simp only [g, MvPolynomial.coeToMvPowerSeries.ringHom_apply,MvPolynomial.coe_X]
  have hm : uM = vM :=
    (MvPolynomial.coe_injective V K) (by change g uM = g vM; rw [h1,h2,he])
  apply rigid_of_function
  intro t₀ y₀ z₀ x₀
  let f : V → K
    | t => t₀
    | y => y₀
    | z => z₀
    | x => x₀
  let E := MvPolynomial.eval₂Hom (RingHom.id K) f
  have hn := congrArg E hm
  simpa only [uM,vM,pM,map_pullback,map_initialForm,Data.map,E,MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_C,RingHom.id_apply,f] using hn


/-- The single homogeneous component, as a subset of the full series ring. -/
def AtWeight (n : ℕ) (f : S K) : Prop := ∀ j : Exp, wt j ≠ n → MvPowerSeries.coeff j f = 0

namespace AtWeight

theorem le {n : ℕ} {f : S K} (h : AtWeight n f) : f ∈ W n :=
  fun j hj => h j (Nat.ne_of_lt hj)

theorem add {n : ℕ} {f g : S K} (hf : AtWeight n f) (hg : AtWeight n g) :
    AtWeight n (f+g) := by
  intro i hi
  rw [map_add,hf i hi,hg i hi,add_zero]

theorem sub {n : ℕ} {f g : S K} (hf : AtWeight n f) (hg : AtWeight n g) :
    AtWeight n (f-g) := by
  intro i hi
  rw [map_sub,hf i hi,hg i hi,sub_zero]

theorem C0 (a : K) : AtWeight 0 (C a) := by
  intro j hj
  rw [MvPowerSeries.coeff_C,if_neg]
  rintro rfl
  exact hj rfl

theorem var (v : V) : AtWeight (wt (Finsupp.single v 1)) (X v : S K) := by
  intro j hj
  rw [MvPowerSeries.coeff_X,if_neg]
  rintro rfl; exact hj rfl

theorem mul {n m : ℕ} {f g : S K} (hf : AtWeight n f) (hg : AtWeight m g) :
    AtWeight (n+m) (f*g) := by
  intro i hi
  rw [MvPowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have he : a+b=i := Finset.mem_antidiagonal.mp hab
  by_cases hn : wt a = n
  · have hm : wt b ≠ m := by
      intro h
      exact hi (by rw [← he,wt_add,hn,h])
    rw [hg b hm,mul_zero]
  · rw [hf a hn,zero_mul]

theorem pow {n : ℕ} {f : S K} (h : AtWeight n f) (m : ℕ) :
    AtWeight (n*m) (f^m) := by
  induction m with
  | zero => simpa using C0 (1 : K)
  | succ m ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem scale {n : ℕ} (a : K) {f : S K} (h : AtWeight n f) : AtWeight n (C a*f) :=
  by simpa only [zero_add] using (C0 a).mul h

end AtWeight

theorem exact_atWeight {n : ℕ} {f g : S K} (hf : AtWeight n f) (hg : AtWeight n g)
    (h : f-g ∈ W (n+1)) : f = g := by
  ext j
  by_cases hj : wt j = n
  · have he := h j (by omega)
    rw [map_sub,sub_eq_zero] at he
    exact he
  · rw [hf j hj,hg j hj]

theorem var_t_weight : AtWeight 1 𝕋 := by
  simpa [wt,weight,readExp] using (AtWeight.var (K := K) t)

theorem var_y_weight : AtWeight 4 𝕐 := by
  simpa [wt,weight,readExp] using (AtWeight.var (K := K) y)

theorem var_z_weight : AtWeight 6 ℤz := by
  simpa [wt,weight,readExp] using (AtWeight.var (K := K) z)

theorem var_x_weight : AtWeight 8 𝕏 := by
  simpa [wt,weight,readExp] using (AtWeight.var (K := K) x)

theorem initial_form_weight {t y z x : S K}
    (ht : AtWeight 1 t) (hy : AtWeight 4 y) (hz : AtWeight 6 z) (hx : AtWeight 8 x) :
    AtWeight 16 (initialForm t y z x) := by
  have h0 := ((hx.pow 2).add (hy.mul (hz.pow 2))).add (hy.pow 4)
  have h1 := (AtWeight.scale (31 : K) (hy.pow 3)).mul (ht.pow 4)
  have h2 := (AtWeight.scale (303 : K) (hy.pow 2)).mul (ht.pow 8)
  have h3 := (AtWeight.scale (1093 : K) hy).mul (ht.pow 12)
  have h4 := (AtWeight.scale (48 : K) hz).mul (ht.pow 10)
  have h5 : AtWeight 16 ((C (1396 : K))*t^16) := AtWeight.scale (1396 : K) (ht.pow 16)
  simpa only [initialForm,map_ofNat] using ((((h0.sub h1).add h2).sub h3).sub h4).add h5

theorem Hstar_atWeight [CharZero K] : AtWeight 16 (Hstar : S K) := by
  rw [Hstar_form]
  exact initial_form_weight var_t_weight var_y_weight var_z_weight var_x_weight

theorem seriesImage_atWeight (p : Data K) : AtWeight 16 (seriesImage p) := by
  let w := (p.map (C (σ := V) (R := K)))
  have ht : AtWeight 1 (w.lam*𝕋) := var_t_weight.scale p.lam
  have hy : AtWeight 4 (w.yimage 𝕋 𝕐) :=
    (var_y_weight.scale p.a).add ((var_t_weight.pow 4).scale p.b)
  have hz : AtWeight 6 (w.c*ℤz + w.ztail 𝕋 𝕐) :=
    (var_z_weight.scale p.c).add
      (((var_t_weight.pow 6).scale p.r₀).add (((var_t_weight.pow 2).scale p.r₁).mul var_y_weight))
  have hx : AtWeight 8 (w.d*𝕏 + w.xtail 𝕋 𝕐 ℤz) :=
    (var_x_weight.scale p.d).add
      (((((var_t_weight.pow 8).scale p.s₀).add (((var_t_weight.pow 4).scale p.s₁).mul var_y_weight)).add
        ((var_y_weight.pow 2).scale p.s₂)).add (((var_t_weight.pow 2).scale p.s₃).mul var_z_weight))
  exact (initial_form_weight ht hy hz hx).scale p.u

/-- Extract the diagonal even if the compared initial equations agree
only modulo W≥17, not as whole series. -/
theorem rigid_of_weightJet [CharZero K] {p : Data K}
    (he : seriesImage p - Hstar ∈ W 17) : Rigid p :=
  rigid_of_series (exact_atWeight (seriesImage_atWeight p) Hstar_atWeight he)


/-- Inputs finite jets and forgets the full weight-preserving map. -/
structure SameJet (n : ℕ) (f g : S K) : Prop where
  low₁ : f ∈ W n
  low₂ : g ∈ W n
  near : f-g ∈ W (n+1)

namespace SameJet

theorem of_atWeight {n : ℕ} {f g : S K} (hg : AtWeight n g) (h : f-g ∈ W (n+1)) :
    SameJet n f g := by
  refine ⟨?_,hg.le,h⟩
  have hh := Ideal.add_mem _ (W_anti (by omega : n≤n+1) h) hg.le
  simpa only [sub_add_cancel] using hh

theorem add {n : ℕ} {f g a b : S K} (h : SameJet n f g) (h₂ : SameJet n a b) :
    SameJet n (f+a) (g+b) :=
  ⟨Ideal.add_mem _ h.low₁ h₂.low₁,Ideal.add_mem _ h.low₂ h₂.low₂,by
    have he : (f+a)-(g+b) = (f-g)+(a-b) := by ring
    rw [he]; exact Ideal.add_mem _ h.near h₂.near⟩

theorem sub {n : ℕ} {f g a b : S K} (h : SameJet n f g) (h₂ : SameJet n a b) :
    SameJet n (f-a) (g-b) :=
  ⟨Ideal.sub_mem _ h.low₁ h₂.low₁,Ideal.sub_mem _ h.low₂ h₂.low₂,by
    have he : (f-a)-(g-b) = (f-g)-(a-b) := by ring
    rw [he]; exact Ideal.sub_mem _ h.near h₂.near⟩

theorem mul {n m : ℕ} {f g a b : S K} (h : SameJet n f g) (h₂ : SameJet m a b) :
    SameJet (n+m) (f*a) (g*b) :=
  ⟨W_mul h.low₁ h₂.low₁,W_mul h.low₂ h₂.low₂,by
    have he : f*a-g*b = (f-g)*a+g*(a-b) := by ring
    rw [he]
    refine Ideal.add_mem _ ?_ ?_
    · exact W_anti (by omega : n+m+1 ≤ (n+1)+m) (W_mul h.near h₂.low₁)
    · exact W_anti (by omega : n+m+1 ≤ n+(m+1)) (W_mul h.low₂ h₂.near)⟩

theorem const (a : K) : SameJet 0 (C a) (C a) :=
  of_atWeight (AtWeight.C0 _) (by simp)

theorem pow {n : ℕ} {a b : S K} (h : SameJet n a b) (r : ℕ) : SameJet (n*r) (a^r) (b^r) := by
  induction r with
  | zero => simpa using const (1 : K)
  | succ r ih => rw [pow_succ,pow_succ,Nat.mul_succ]; exact ih.mul h

theorem scale {n : ℕ} {f g : S K} (h : SameJet n f g) (a : K) :
    SameJet n (C a * f) (C a * g) := by simpa only [zero_add] using (const a).mul h

end SameJet

theorem initial_form_jet {t y z x t₀ y₀ z₀ x₀ : S K}
    (ht : SameJet 1 t t₀) (hy : SameJet 4 y y₀) (hz : SameJet 6 z z₀) (hx : SameJet 8 x x₀) :
    SameJet 16 (initialForm t y z x) (initialForm t₀ y₀ z₀ x₀) := by
  have h0 := ((hx.pow 2).add (hy.mul (hz.pow 2))).add (hy.pow 4)
  have h1 := ((hy.pow 3).scale (31 : K)).mul (ht.pow 4)
  have h2 := ((hy.pow 2).scale (303 : K)).mul (ht.pow 8)
  have h3 := (hy.scale (1093 : K)).mul (ht.pow 12)
  have h4 := (hz.scale (48 : K)).mul (ht.pow 10)
  have h5 := (ht.pow 16).scale (1396 : K)
  simpa only [initialForm,map_ofNat] using ((((h0.sub h1).add h2).sub h3).sub h4).add h5

/-- Precisely the leading coordinate data allowed by the source after
weight preservation, with no assertion of diagonality. -/
structure LeadingInput (p : Data K) (u : S K) (φ : S K →ₐ[K] S K) : Prop where
  unit_jet : u-C p.u ∈ W 1
  t_jet : φ 𝕋 - C p.lam*𝕋 ∈ W 2
  y_jet : φ 𝕐 - (p.map C).yimage 𝕋 𝕐 ∈ W 5
  z_jet : φ ℤz - (C p.c*ℤz + (p.map C).ztail 𝕋 𝕐) ∈ W 7
  x_jet : φ 𝕏 - (C p.d*𝕏 + (p.map C).xtail 𝕋 𝕐 ℤz) ∈ W 9

theorem leadingH_jet [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (h : LeadingInput p u φ) : u*φ Hstar - seriesImage p ∈ W 17 := by
  let w : Data (S K) := p.map C
  have hu := SameJet.of_atWeight (AtWeight.C0 p.u) h.unit_jet
  have ht := SameJet.of_atWeight (var_t_weight.scale p.lam) h.t_jet
  have hy₀ : AtWeight 4 (w.yimage 𝕋 𝕐) :=
    (var_y_weight.scale p.a).add ((var_t_weight.pow 4).scale p.b)
  have hz₀ : AtWeight 6 (w.c*ℤz + w.ztail 𝕋 𝕐) :=
    (var_z_weight.scale p.c).add
      (((var_t_weight.pow 6).scale p.r₀).add (((var_t_weight.pow 2).scale p.r₁).mul var_y_weight))
  have hx₀ : AtWeight 8 (w.d*𝕏 + w.xtail 𝕋 𝕐 ℤz) :=
    (var_x_weight.scale p.d).add
      (((((var_t_weight.pow 8).scale p.s₀).add (((var_t_weight.pow 4).scale p.s₁).mul var_y_weight)).add
        ((var_y_weight.pow 2).scale p.s₂)).add (((var_t_weight.pow 2).scale p.s₃).mul var_z_weight))
  have hφ := initial_form_jet ht (SameJet.of_atWeight hy₀ h.y_jet)
    (SameJet.of_atWeight hz₀ h.z_jet) (SameJet.of_atWeight hx₀ h.x_jet)
  have hh := (hu.mul hφ).near
  rw [Hstar_form]
  change u * φ.toRingHom (initialForm 𝕋 𝕐 ℤz 𝕏) - seriesImage p ∈ W 17
  rw [map_initialForm φ.toRingHom]
  exact hh

theorem H_c_weight17 [CharZero K] (c : K) : (H_c c : S K) - Hstar ∈ W 17 := by
  have ha := W_anti (by decide : 17≤23) (H_c_mod23 c)
  have hb := W_anti (by decide : 17≤18) (H_tail (K := K))
  have hc : (H₁ : S K) ∈ W 17 :=
    normal_above (d := 8) (p := nextPart) (by decide +kernel)
  have hd : C c*δ ∈ W 17 :=
    Ideal.mul_mem_left _ _ (W_anti (by decide : 17≤21) (δ_weight (K := K)))
  have he : (H_c c : S K)-Hstar =
    (H_c c-(H+C c*δ)) + (H-Hstar-H₁) + H₁ + C c*δ := by ring
  rw [he]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ha hb) hc) hd

/-- Necessary diagonal form from an actual contact equation and the
prior weight-preserving leading data. As in the paper 4167–4188,
this does not yet use the weight-17 obstruction to rescaling t. -/
theorem rigid_of_contact [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (hl : LeadingInput p u φ)
    (hW : ∀ f : S K, f ∈ W 17 → φ f ∈ W 17)
    {c c' : K} (he : u*φ (H_c c) - H_c c' ∈ W 17) : Rigid p := by
  apply rigid_of_weightJet
  have hφ : u*φ (H_c c)-u*φ Hstar ∈ W 17 := by
    rw [← mul_sub,← map_sub]
    exact Ideal.mul_mem_left _ _ (hW _ (H_c_weight17 c))
  have hr : seriesImage p - Hstar =
      (u*φ (H_c c)-H_c c') -(u*φ (H_c c)-u*φ Hstar) -
      (u*φ Hstar-seriesImage p) + (H_c c'-Hstar) := by ring
  rw [hr]
  exact Ideal.add_mem _
    (Ideal.sub_mem _ (Ideal.sub_mem _ he hφ) (leadingH_jet hl)) (H_c_weight17 c')


/-- The earlier separating functional for the first-order change in t
is supported in weight 17; it annihilates all of W≥18. -/
theorem pair_small_support {u : Poly} {n : ℕ}
    (h : u.all (fun q => weight q.1 < n) = true) {q : S K} (hq : q ∈ W n) :
    pair u (table q) = 0 := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    rcases x with ⟨i,a⟩
    simp only [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have hz : table q i = 0 := hq (exponent i) (by simpa [wt] using h.1)
    rw [pair, hz, ih h.2, mul_zero, add_zero]

set_option maxRecDepth 8192 in
theorem sepH1_support18 : sepH1.all (fun q => weight q.1 < 18) = true := by decide +kernel

theorem H₁_not_in_T_mod18 [CharZero K] : (H₁ : S K) ∉ contactIdeal Hstar ⊔ W 18 := by
  intro h
  obtain ⟨a,ha,b,hb,he⟩ := Submodule.mem_sup.mp h
  have ha' : InContact initial ((N : K)⁻¹ ^ 8) (table a) :=
    to_table (d := 8) (Ideal.mem_sup_left ha)
  have ht₀ := detectH1.vanishes ha'
  have ht₁ := pair_small_support sepH1_support18 hb
  have ht : pair sepH1 (table (H₁ : S K)) = 0 := by
    rw [← he]
    have hp : table (a+b) = (fun i => table a i + table b i) := by
      funext i
      exact map_add _ _ _
    rw [hp,pair_add,ht₀,ht₁,add_zero]
  have hN : (N : K) ≠ 0 := by norm_num [N]
  unfold H₁ at ht
  rw [table_normal] at ht
  change pair sepH1 (fun i => ((N : K)⁻¹ ^ 8) * (coeff nextPart) i) = 0 at ht
  rw [pair_scale,pair_coeff,sepH1_value] at ht
  simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at ht
  exact (mul_ne_zero (pow_ne_zero 8 (inv_ne_zero hN))
    (mul_ne_zero (by norm_num : (13024 : K) ≠ 0) (pow_ne_zero 8 hN))) ht

theorem rescaling_trivial_weight18 [CharZero K] {l : K}
    (h : C (l-1)*H₁ ∈ contactIdeal Hstar ⊔ W 18) : l=1 :=
  sub_eq_zero.mp (scalar_zero H₁_not_in_T_mod18 h)


theorem initial_scale {A : Type*} [CommRing A] (l t y z x : A) :
    initialForm (l*t) (l^4*y) (l^6*z) (l^8*x) =
      l^16 * initialForm t y z x := by
  unfold initialForm
  ring

def diagonalData (l : K) : Data K :=
  ⟨l,l^4,0,l^6,l^8,l⁻¹^16,0,0,0,0,0,0⟩

/-- Weight 16 genuinely does not force l=1. This is a check on the
need for the independent weight-17 obstruction, not a counterexample
to the source theorem. -/
theorem diagonal_preserves [CharZero K] {l : K} (hl : l ≠ 0) :
    seriesImage (diagonalData l) = Hstar := by
  have h : (C (l⁻¹^16) * (C l)^16 : S K) = 1 := by
    rw [← map_pow,← map_mul,← mul_pow,inv_mul_cancel₀ hl,one_pow,map_one]
  unfold seriesImage diagonalData Data.map Data.pullback Data.yimage Data.ztail Data.xtail
  simp only [map_zero,map_pow,zero_mul,add_zero]
  rw [initial_scale,← mul_assoc]
  rw [map_pow] at h
  rw [h,one_mul,Hstar_form]

theorem weight16_alone_nontrivial [CharZero K] :
    ∃ p : Data K, seriesImage p - Hstar ∈ W 17 ∧ p.lam ≠ 1 := by
  refine ⟨diagonalData 2,?_,by simp [diagonalData]⟩
  rw [diagonal_preserves (by norm_num : (2 : K) ≠ 0)]
  simp

end Leading
end HigherReconstruction.D5Contact.Formal

