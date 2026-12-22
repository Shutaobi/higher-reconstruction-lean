import HigherReconstruction.D5Leading

/-!
# The parameter-scale test in actual weight 17

Source: 4189–4194 in the December 15 manuscript. This module computes
the first-order Taylor error from four coordinate shifts; it does not
postulate membership in the extended contact ideal. The preceding step
from an ordinary contact jet to weighted triangular leading data is
still a separate obligation.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Leading

open MvPowerSeries (C X)
open V
variable {K : Type*} [Field K]

local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

def zSlope (K : Type*) [Field K] : K := -(2792:K)/3

def nextForm {A : Type*} [CommRing A] (a t y z : A) : A :=
  -80*y^3*t^5 + 1984*y^2*t^9 - 14544*y*t^13 + a*z*t^11 + 34976*t^17

theorem map_nextForm {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a t y z : A) : f (nextForm a t y z) = nextForm (f a) (f t) (f y) (f z) := by
  simp [nextForm,map_ofNat]

def tripleH17 : Poly :=
  [(⟨5,3,0,0⟩,-240),(⟨9,2,0,0⟩,5952),(⟨13,1,0,0⟩,-43632),
    (⟨11,0,1,0⟩,-2792),(⟨17,0,0,0⟩,104928)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem next_check :
    zeroTest (collect (shift origin 3 nextPart ++ shift origin (-(N^8)) tripleH17)) = true :=
  by decide +kernel

theorem native_tripleH17 [CharZero K] :
    (native tripleH17 : S K) = C (3:K) * nextForm (C (zSlope K)) 𝕋 𝕐 ℤz := by
  have hSlope : (C (3:K) * C (zSlope K) : S K) = -(2792 : S K) := by
    have eqn : (3:K)*zSlope K = -2792 := by unfold zSlope; ring
    rw [← map_mul,eqn,map_neg,map_ofNat]
  simp only [tripleH17,native,mono_factor_coords,Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat,
    pow_zero,pow_one,mul_one,add_zero,nextForm]
  calc
    _ = 3*(-80*𝕐^3*𝕋^5 + 1984*𝕐^2*𝕋^9 - 14544*𝕐*𝕋^13 + 34976*𝕋^17) +
        (C (3 : K) * C (zSlope K))*ℤz*𝕋^11 := by rw [hSlope]; ring
    _ = _ := by rw [map_ofNat]; ring

theorem H₁_form [CharZero K] : (H₁ : S K) = nextForm (C (zSlope K)) 𝕋 𝕐 ℤz := by
  have hn : (N : K) ≠ 0 := by norm_num [N]
  have h := native_zero (K := K) next_check
  rw [native_append,native_scale,native_scale] at h
  simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_pow,map_neg,neg_mul,← sub_eq_add_neg,sub_eq_zero] at h
  have h' : (C (3 : K) * H₁ : S K) = native tripleH17 := by
    calc
      _ = C ((N : K)⁻¹^8) * (C (3:K) * native nextPart) := by simp only [H₁,normal]; ring
      _ = _ := by
        rw [h,← mul_assoc,← map_mul,← mul_pow,inv_mul_cancel₀ hn,one_pow,map_one,one_mul]
  have hu : IsUnit (C (3 : K) : S K) :=
    (isUnit_iff_ne_zero.mpr (by norm_num : (3:K) ≠ 0)).map C
  exact hu.mul_left_cancel (h'.trans (native_tripleH17 (K := K)))

theorem H_c_weight18 [CharZero K] (c : K) : (H_c c : S K) - (Hstar+H₁) ∈ W 18 := by
  have ha := W_anti (by decide : 18 ≤ 23) (H_c_mod23 c)
  have hb : C c*δ ∈ W 18 :=
    Ideal.mul_mem_left _ _ (W_anti (by decide : 18≤21) (δ_weight (K := K)))
  have he : (H_c c : S K)-(Hstar+H₁) =
      (H_c c-(H+C c*δ)) + (H-Hstar-H₁) + C c*δ := by ring
  rw [he]
  exact Ideal.add_mem _ (Ideal.add_mem _ ha H_tail) hb

theorem next_form_jet (a : K) {t y z t₀ y₀ z₀ : S K}
    (ht : SameJet 1 t t₀) (hy : SameJet 4 y y₀) (hz : SameJet 6 z z₀) :
    SameJet 17 (nextForm (C a) t y z) (nextForm (C a) t₀ y₀ z₀) := by
  have h0 := ((hy.pow 3).scale (-80 : K)).mul (ht.pow 5)
  have h1 := ((hy.pow 2).scale (1984 : K)).mul (ht.pow 9)
  have h2 := (hy.scale (14544 : K)).mul (ht.pow 13)
  have h3 := (hz.scale a).mul (ht.pow 11)
  have h4 := (ht.pow 17).scale (34976 : K)
  simpa only [nextForm,map_ofNat,map_neg] using (((h0.add h1).sub h2).add h3).add h4

theorem next_scale {A : Type*} [CommRing A] (a l t y z : A) :
    nextForm a (l*t) (l^4*y) (l^6*z) = l^17 * nextForm a t y z := by
  unfold nextForm; ring


/-- First-order Taylor data in the weighted filtration, with an actual
quadratic remainder, before any use of contact ideals. -/
structure OneStep (n : ℕ) (a b v : S K) : Prop where
  base : b ∈ W n
  first : v ∈ W (n+1)
  rest : a - (b+v) ∈ W (n+2)

namespace OneStep

theorem of_jet {n : ℕ} {a b : S K} (h : SameJet n a b) : OneStep n a b (a-b) := by
  refine ⟨h.low₂,h.near,?_⟩
  have he : a-(b+(a-b))=0 := by ring
  rw [he]
  exact Ideal.zero_mem _

theorem low {n : ℕ} {a b v : S K} (h : OneStep n a b v) : a ∈ W n := by
  have hh := Ideal.add_mem _ (W_anti (by omega : n ≤ n+2) h.rest)
    (Ideal.add_mem _ h.base (W_anti (by omega : n ≤ n+1) h.first))
  simpa only [sub_add_cancel] using hh

theorem add {n : ℕ} {a b v c d w : S K} (h : OneStep n a b v) (h' : OneStep n c d w) :
    OneStep n (a+c) (b+d) (v+w) := by
  refine ⟨Ideal.add_mem _ h.base h'.base,Ideal.add_mem _ h.first h'.first,?_⟩
  have he : (a+c)-((b+d)+(v+w)) = (a-(b+v))+(c-(d+w)) := by ring
  rw [he]; exact Ideal.add_mem _ h.rest h'.rest

theorem sub {n : ℕ} {a b v c d w : S K} (h : OneStep n a b v) (h' : OneStep n c d w) :
    OneStep n (a-c) (b-d) (v-w) := by
  refine ⟨Ideal.sub_mem _ h.base h'.base,Ideal.sub_mem _ h.first h'.first,?_⟩
  have he : (a-c)-((b-d)+(v-w)) = (a-(b+v))-(c-(d+w)) := by ring
  rw [he]; exact Ideal.sub_mem _ h.rest h'.rest

theorem mul {n m : ℕ} {a b v c d w : S K} (h : OneStep n a b v) (h' : OneStep m c d w) :
    OneStep (n+m) (a*c) (b*d) (v*d+b*w) := by
  refine ⟨W_mul h.base h'.base,?_ ,?_⟩
  · exact Ideal.add_mem _ (W_anti (by omega : n+m+1≤(n+1)+m) (W_mul h.first h'.base))
      (W_anti (by omega : n+m+1≤n+(m+1)) (W_mul h.base h'.first))
  · have he : a*c-(b*d+(v*d+b*w)) = (a-(b+v))*c+(b+v)*(c-(d+w))+v*w := by ring
    rw [he]
    have hbv : b+v ∈ W n := Ideal.add_mem _ h.base (W_anti (by omega : n≤n+1) h.first)
    refine Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_
    · exact W_anti (by omega : n+m+2≤(n+2)+m) (W_mul h.rest h'.low)
    · exact W_anti (by omega : n+m+2≤n+(m+2)) (W_mul hbv h'.rest)
    · exact W_anti (by omega : n+m+2≤(n+1)+(m+1)) (W_mul h.first h'.first)

theorem scale {n : ℕ} {a b v : S K} (s : K) (h : OneStep n a b v) :
    OneStep n (C s*a) (C s*b) (C s*v) := by
  refine ⟨Ideal.mul_mem_left _ _ h.base,Ideal.mul_mem_left _ _ h.first,?_⟩
  simp only [← mul_add,← mul_sub]
  exact Ideal.mul_mem_left _ _ h.rest

theorem power_first (b v : S K) (r : ℕ) :
    ((r : S K)*b^(r-1)*v)*b + b^r*v = ((r+1 : ℕ) : S K)*b^r*v := by
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]
    ring

theorem pow {n : ℕ} {a b v : S K} (h : OneStep n a b v) (r : ℕ) :
    OneStep (n*r) (a^r) (b^r) ((r : S K)*b^(r-1)*v) := by
  induction r with
  | zero =>
    simp only [Nat.mul_zero,pow_zero,Nat.cast_zero,zero_mul]
    exact ⟨by intro i hi; omega,Ideal.zero_mem _,by simp⟩
  | succ r ih =>
    have hn : r+1-1=r := by omega
    rw [Nat.mul_succ,pow_succ,pow_succ,hn,← power_first]
    exact ih.mul h

end OneStep

def gradT {A : Type*} [CommRing A] (t y z : A) : A :=
  -124*y^3*t^3 + 2424*y^2*t^7 - 13116*y*t^11 - 480*z*t^9 + 22336*t^15

def gradY {A : Type*} [CommRing A] (t y z : A) : A :=
  z^2 + 4*y^3 - 93*y^2*t^4 + 606*y*t^8 - 1093*t^12

def gradZ {A : Type*} [CommRing A] (t y z : A) : A :=
  2*y*z - 48*t^10

def gradX {A : Type*} [CommRing A] (x : A) : A := 2*x

def linearInitial {A : Type*} [CommRing A] (t y z x dt dy dz dx : A) : A :=
  gradT t y z * dt + gradY t y z * dy + gradZ t y z * dz + gradX x * dx

theorem initial_first_jet {t y z x t₀ y₀ z₀ x₀ dt dy dz dx : S K}
    (ht : OneStep 1 t t₀ dt) (hy : OneStep 4 y y₀ dy) (hz : OneStep 6 z z₀ dz)
    (hx : OneStep 8 x x₀ dx) :
    OneStep 16 (initialForm t y z x) (initialForm t₀ y₀ z₀ x₀)
      (linearInitial t₀ y₀ z₀ x₀ dt dy dz dx) := by
  have h0 := ((hx.pow 2).add (hy.mul (hz.pow 2))).add (hy.pow 4)
  have h1 := ((hy.pow 3).scale (31 : K)).mul (ht.pow 4)
  have h2 := ((hy.pow 2).scale (303 : K)).mul (ht.pow 8)
  have h3 := (hy.scale (1093 : K)).mul (ht.pow 12)
  have h4 := (hz.scale (48 : K)).mul (ht.pow 10)
  have h5 := (ht.pow 16).scale (1396 : K)
  have hh := ((((h0.sub h1).add h2).sub h3).sub h4).add h5
  simp only [map_ofNat, Nat.cast_ofNat,show 2-1=1 by decide,
    show 3-1=2 by decide,show 4-1=3 by decide,show 8-1=7 by decide,show 10-1=9 by decide,
    show 12-1=11 by decide,show 16-1=15 by decide,pow_one] at hh
  convert hh using 1
  simp only [linearInitial,gradT,gradY,gradZ,gradX]
  ring


theorem series_deriv_sub (u : V) (a b : S K) : deriv u (a-b) = deriv u a - deriv u b := by
  ext i
  rw [coeff_deriv,map_sub,map_sub,coeff_deriv,coeff_deriv,mul_sub]

theorem series_deriv_ofNat (u : V) (n : ℕ) [n.AtLeastTwo] :
    deriv u (OfNat.ofNat n : S K) = 0 := by
  rw [← map_ofNat (C (σ := V) (R := K)),deriv_C]

theorem series_deriv_pow (u : V) (a : S K) (r : ℕ) :
    deriv u (a^r) = (r : S K)*a^(r-1)*deriv u a := by
  induction r with
  | zero => simpa using deriv_C u (1:K)
  | succ r ih =>
    rw [pow_succ,deriv_mul,ih]
    simpa only [show r+1-1=r by omega] using OneStep.power_first a (deriv u a) r

def gradOriginal (u : V) : S K :=
  match u with
  | t => gradT 𝕋 𝕐 ℤz
  | y => gradY 𝕋 𝕐 ℤz
  | z => gradZ 𝕋 𝕐 ℤz
  | x => gradX 𝕏

theorem grad_original [CharZero K] (u : V) :
    deriv u (Hstar : S K) = gradOriginal u := by
  rw [Hstar_form]
  have h31 (v : V) : deriv v (31 : S K) = 0 := series_deriv_ofNat v 31
  have h303 (v : V) : deriv v (303 : S K) = 0 := series_deriv_ofNat v 303
  have h1093 (v : V) : deriv v (1093 : S K) = 0 := series_deriv_ofNat v 1093
  have h48 (v : V) : deriv v (48 : S K) = 0 := series_deriv_ofNat v 48
  have h1396 (v : V) : deriv v (1396 : S K) = 0 := series_deriv_ofNat v 1396
  cases u <;>
    simp [initialForm,gradOriginal,gradT,gradY,gradZ,gradX,deriv_add,series_deriv_sub,
      deriv_mul,h31,h303,h1093,h48,h1396,series_deriv_pow,deriv_X] <;> ring

theorem gradT_scale {A : Type*} [CommRing A] (l t y z : A) :
    gradT (l*t) (l^4*y) (l^6*z) = l^15 * gradT t y z := by unfold gradT; ring
theorem gradY_scale {A : Type*} [CommRing A] (l t y z : A) :
    gradY (l*t) (l^4*y) (l^6*z) = l^12 * gradY t y z := by unfold gradY; ring
theorem gradZ_scale {A : Type*} [CommRing A] (l t y z : A) :
    gradZ (l*t) (l^4*y) (l^6*z) = l^10 * gradZ t y z := by unfold gradZ; ring

def leadT (p : Data K) : S K := C p.lam*𝕋
def leadY (p : Data K) : S K := C p.a*𝕐
def leadZ (p : Data K) : S K := C p.c*ℤz
def leadX (p : Data K) : S K := C p.d*𝕏

def diagInitial (p : Data K) : S K := initialForm (leadT p) (leadY p) (leadZ p) (leadX p)

def diagNext (p : Data K) : S K := nextForm (C (zSlope K)) (leadT p) (leadY p) (leadZ p)

def linCorrection (p : Data K) (φ : S K →ₐ[K] S K) : S K :=
  linearInitial (leadT p) (leadY p) (leadZ p) (leadX p)
    (φ 𝕋-leadT p) (φ 𝕐-leadY p) (φ ℤz-leadZ p) (φ 𝕏-leadX p)

structure DiagInput (p : Data K) (u : S K) (φ : S K →ₐ[K] S K) : Prop where
  u_jet : u-C p.u ∈ W 1
  tj : SameJet 1 (φ 𝕋) (leadT p)
  yj : SameJet 4 (φ 𝕐) (leadY p)
  zj : SameJet 6 (φ ℤz) (leadZ p)
  xj : SameJet 8 (φ 𝕏) (leadX p)

theorem DiagInput.of_rigid {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (h : LeadingInput p u φ) (r : Rigid p) : DiagInput p u φ := by
  refine ⟨h.unit_jet,?_,?_,?_,?_⟩
  · exact SameJet.of_atWeight (var_t_weight.scale p.lam) h.t_jet
  · apply SameJet.of_atWeight (var_y_weight.scale p.a)
    simpa [leadY,Data.yimage,Data.map,r.b] using h.y_jet
  · apply SameJet.of_atWeight (var_z_weight.scale p.c)
    simpa [leadZ,Data.ztail,Data.map,r.r₀,r.r₁] using h.z_jet
  · apply SameJet.of_atWeight (var_x_weight.scale p.d)
    simpa [leadX,Data.xtail,Data.map,r.s₀,r.s₁,r.s₂,r.s₃] using h.x_jet

theorem DiagInput.taylor [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (d : DiagInput p u φ) : OneStep 16 (φ Hstar) (diagInitial p) (linCorrection p φ) := by
  have h := initial_first_jet (OneStep.of_jet d.tj) (OneStep.of_jet d.yj)
      (OneStep.of_jet d.zj) (OneStep.of_jet d.xj)
  rw [Hstar_form]
  change OneStep 16 (φ.toRingHom (initialForm 𝕋 𝕐 ℤz 𝕏)) _ _
  rw [map_initialForm]
  exact h

theorem DiagInput.nextJet [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (d : DiagInput p u φ) : SameJet 17 (φ H₁) (diagNext p) := by
  rw [H₁_form]
  change SameJet 17 (φ.toRingHom (nextForm (C (zSlope K)) 𝕋 𝕐 ℤz)) _
  rw [map_nextForm]
  have hC : φ.toRingHom (C (zSlope K)) = C (zSlope K) := φ.commutes _
  rw [hC]
  exact next_form_jet (zSlope K) d.tj d.yj d.zj


theorem Rigid.scalar_power {p : Data K} (r : Rigid p) :
    (C p.u * (C p.lam)^16 : S K) = 1 := by
  rw [r.u,← map_pow,← map_mul,← mul_pow,inv_mul_cancel₀ r.lam_ne,one_pow,map_one]

theorem Rigid.diagInitial_eq [CharZero K] {p : Data K} (r : Rigid p) :
    (diagInitial p : S K) = (C p.lam)^16 * Hstar := by
  have sign_x (a b c d : S K) : initialForm a b c (-d) = initialForm a b c d := by
    simp only [initialForm,neg_sq]
  rw [diagInitial,leadT,leadY,leadZ,leadX,r.a,r.c,Hstar_form]
  rcases r.d with hn|hn
  · rw [hn,map_pow,map_pow,map_pow,initial_scale]
  · rw [hn,map_neg,neg_mul,map_pow,map_pow,map_pow,sign_x,initial_scale]

theorem Rigid.scaledInitial [CharZero K] {p : Data K} (r : Rigid p) :
    (C p.u * diagInitial p : S K) = Hstar := by
  rw [r.diagInitial_eq,← mul_assoc,r.scalar_power,one_mul]

theorem Rigid.scaledNext [CharZero K] {p : Data K} (r : Rigid p) :
    (C p.u * diagNext p : S K) = C p.lam * H₁ := by
  rw [diagNext,leadT,leadY,leadZ,r.a,r.c,map_pow,map_pow,next_scale,H₁_form]
  rw [show (17 : ℕ) = 16+1 from rfl,pow_succ,← mul_assoc,← mul_assoc,r.scalar_power,one_mul]

theorem derivative_in_contact (v : V) : deriv v (Hstar : S K) ∈ contactIdeal Hstar := by
  apply Ideal.subset_span
  cases v <;> simp

theorem equation_in_contact : (Hstar : S K) ∈ contactIdeal Hstar :=
  Ideal.subset_span (by simp)

theorem Rigid.linCorrection_mem [CharZero K] {p : Data K} (r : Rigid p) (φ : S K →ₐ[K] S K) :
    linCorrection p φ ∈ contactIdeal Hstar := by
  have ht : gradT (leadT p) (leadY p) (leadZ p) = (C p.lam)^15 * deriv t Hstar := by
    rw [grad_original,leadT,leadY,leadZ,r.a,r.c,map_pow,map_pow]
    exact gradT_scale _ _ _ _
  have hy : gradY (leadT p) (leadY p) (leadZ p) = (C p.lam)^12 * deriv y Hstar := by
    rw [grad_original,leadT,leadY,leadZ,r.a,r.c,map_pow,map_pow]
    exact gradY_scale _ _ _ _
  have hz : gradZ (leadT p) (leadY p) (leadZ p) = (C p.lam)^10 * deriv z Hstar := by
    rw [grad_original,leadT,leadY,leadZ,r.a,r.c,map_pow,map_pow]
    exact gradZ_scale _ _ _ _
  have hx : gradX (leadX p) = C p.d * deriv x Hstar := by
    rw [grad_original]
    simp only [gradOriginal,gradX,leadX]
    ring
  rw [linCorrection,linearInitial,ht,hy,hz,hx]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.add_mem _ ?_ ?_) ?_) ?_
  all_goals
    apply Ideal.mul_mem_right
    exact Ideal.mul_mem_left _ _ (derivative_in_contact _)

def unitCorrection (p : Data K) (u : S K) (φ : S K →ₐ[K] S K) : S K :=
  C p.u * linCorrection p φ + (u-C p.u)*diagInitial p

theorem Rigid.unitCorrection_mem [CharZero K] {p : Data K} (r : Rigid p)
    (u : S K) (φ : S K →ₐ[K] S K) : unitCorrection p u φ ∈ contactIdeal Hstar := by
  rw [unitCorrection,r.diagInitial_eq]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (r.linCorrection_mem φ))
    (Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ equation_in_contact))

/-- Concrete comparison of actual equations at weight 17. The full
error has an explicit contact-ideal summand, namely unitCorrection. -/
theorem transformed_weight18 [CharZero K] {p : Data K}
    {u : S K} {φ : S K →ₐ[K] S K}
    (d : DiagInput p u φ) (r : Rigid p)
    (hW18 : ∀ f : S K, f ∈ W 18 → φ f ∈ W 18) (c : K) :
    u*φ (H_c c) - (Hstar+C p.lam*H₁+unitCorrection p u φ) ∈ W 18 := by
  have hφ : φ (H_c c)-(φ Hstar+φ H₁) ∈ W 18 := by
    rw [← map_add,← map_sub]
    exact hW18 _ (H_c_weight18 c)
  have hT := d.taylor
  have hN := d.nextJet
  have hsum : φ (H_c c)-(diagInitial p+diagNext p+linCorrection p φ) ∈ W 18 := by
    have h :
        φ (H_c c)-(diagInitial p+diagNext p+linCorrection p φ) =
        (φ (H_c c)-(φ Hstar+φ H₁)) +
        (φ Hstar-(diagInitial p+linCorrection p φ)) + (φ H₁-diagNext p) := by ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.add_mem _ hφ hT.rest) hN.near
  have hmul : u*φ (H_c c) - (C p.u*diagInitial p+C p.u*diagNext p+unitCorrection p u φ) ∈ W 18 := by
    have h :
        u*φ (H_c c) - (C p.u*diagInitial p+C p.u*diagNext p+unitCorrection p u φ) =
        u*(φ (H_c c)-(diagInitial p+diagNext p+linCorrection p φ)) +
        (u-C p.u)*(diagNext p+linCorrection p φ) := by
      unfold unitCorrection; ring
    rw [h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hsum)
      (W_mul (a := 1) (b := 17) d.u_jet (Ideal.add_mem _ hN.low₂ hT.first))
  rw [r.scaledInitial,r.scaledNext] at hmul
  exact hmul

/-- The missing contact-ideal membership is derived, not taken as a
hypothesis. The earlier preservation of weights is recorded explicitly. -/
theorem rescaling_obstruction [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (hl : LeadingInput p u φ) (r : Rigid p)
    (hW18 : ∀ f : S K, f ∈ W 18 → φ f ∈ W 18) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ W 18) :
    C (p.lam-1)*H₁ ∈ contactIdeal Hstar ⊔ W 18 := by
  have h := transformed_weight18 (DiagInput.of_rigid hl r) r hW18 c
  have h' := H_c_weight18 c'
  have hr : C (p.lam-1)*H₁+unitCorrection p u φ ∈ W 18 := by
    have heq : C (p.lam-1)*H₁+unitCorrection p u φ =
        (u*φ (H_c c)-H_c c')+(H_c c'-(Hstar+H₁)) -
        (u*φ (H_c c)-(Hstar+C p.lam*H₁+unitCorrection p u φ)) := by
      simp only [map_sub,map_one]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ he h') h
  have hsum := Ideal.mem_sup_right (S := contactIdeal Hstar) hr
  have ht := Ideal.mem_sup_left (T := W 18) (r.unitCorrection_mem u φ)
  simpa only [add_sub_cancel_right] using Ideal.sub_mem _ hsum ht

theorem lam_one_of_contact [CharZero K] {p : Data K} {u : S K} {φ : S K →ₐ[K] S K}
    (hl : LeadingInput p u φ)
    (hW17 : ∀ f : S K, f ∈ W 17 → φ f ∈ W 17)
    (hW18 : ∀ f : S K, f ∈ W 18 → φ f ∈ W 18) {c c' : K}
    (he : u*φ (H_c c) - H_c c' ∈ W 18) : Rigid p ∧ p.lam=1 := by
  have r := rigid_of_contact hl hW17 (W_anti (by decide : 17 ≤ 18) he)
  exact ⟨r,rescaling_trivial_weight18 (rescaling_obstruction hl r hW18 he)⟩

end Leading
end HigherReconstruction.D5Contact.Formal

