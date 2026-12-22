import HigherReconstruction.D5OrdinaryFamilyJet

/-!
# Ordinary ideal algebra for the unrestricted contact comparison

The approximating linear forms and the coordinate-kill homomorphism
are inputs here. This proves the actual degree-two/three quotient
relations, before separately identifying them as polynomial equalities.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace OrdinaryContactJets

open V
open Singular (ordinary)
open MvPowerSeries (C X)
variable {K : Type*} [Field K]
local notation "m" => ordinary K
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 8192

def OrdinaryPreserving (φ : S K →ₐ[K] S K) : Prop :=
  ∀ f : S K, f ∈ m → φ f ∈ m

theorem map_mpow {φ : S K →ₐ[K] S K} (hφ : OrdinaryPreserving φ)
    {n : ℕ} {f : S K} (hf : f ∈ m^n) : φ f ∈ m^n := by
  have hmap : Ideal.map φ.toRingHom m ≤ m := Ideal.map_le_iff_le_comap.mpr hφ
  have hpow (j : ℕ) : (Ideal.map φ.toRingHom m)^j ≤ m^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,pow_succ]
      exact Ideal.mul_mono ih hmap
  apply hpow n
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem φ.toRingHom hf

theorem coordinate_mem (j : V) : (X j : S K) ∈ m := Ideal.subset_span ⟨j,rfl⟩

theorem mul_levels {n p : ℕ} {a b : S K} (ha : a ∈ m^n) (hb : b ∈ m^p) :
    a*b ∈ m^(n+p) := by rw [pow_add]; exact Ideal.mul_mem_mul ha hb

theorem mem_one {f : S K} (h : f ∈ m) : f ∈ m^1 := by rwa [pow_one]

theorem mem_of_near_one {f g : S K} (hf : f ∈ m) (hfg : f-g ∈ m^2) : g ∈ m := by
  have hh : f-g ∈ m := by
    simpa only [pow_one] using (Ideal.pow_le_pow_right (I:=m) (by decide : 1≤2) hfg)
  simpa only [sub_sub_cancel] using Ideal.sub_mem _ hf hh

theorem cubic_mem {f g : S K} (hf : f ∈ m) (hg : g ∈ m) : f*g^2 ∈ m^3 :=
  mul_levels (mem_one hf) (Ideal.pow_mem_pow hg 2)

theorem square_near {f g : S K} (hf : f ∈ m) (hfg : f-g ∈ m^2) : f^2-g^2 ∈ m^3 := by
  have hg := mem_of_near_one hf hfg
  have hh : f^2-g^2=(f-g)*(f+g) := by ring
  rw [hh]
  exact mul_levels hfg (mem_one (Ideal.add_mem _ hf hg))

/-- Reduce actual H_c contact to the genuine cubic hypersurface jet.
The only place needing the exact Cartan model here is family_mod_four. -/
theorem actual_contact_four [CharZero K] {φ : S K →ₐ[K] S K} (hφ : OrdinaryPreserving φ)
    {u : S K} {c c' : K} (he : u*φ (H_c c)-H_c c' ∈ m^23) :
    u*((φ 𝕏)^2+φ 𝕐*(φ ℤz)^2) - (𝕏^2+𝕐*ℤz^2) ∈ m^4 := by
  have hE := Ideal.pow_le_pow_right (I:=m) (by decide : 4≤23) he
  have hF := map_mpow hφ (OrdinaryFamilyJet.family_mod_four c)
  simp only [map_sub,map_add,map_mul,map_pow] at hF
  have hh : u*((φ 𝕏)^2+φ 𝕐*(φ ℤz)^2) - (𝕏^2+𝕐*ℤz^2) =
      (u*φ (H_c c)-H_c c') -
      u*(φ (H_c c)-((φ 𝕏)^2+φ 𝕐*(φ ℤz)^2)) +
      (H_c c'-(𝕏^2+𝕐*ℤz^2)) := by ring
  rw [hh]
  exact Ideal.add_mem _ (Ideal.sub_mem _ hE (Ideal.mul_mem_left _ _ hF))
    (OrdinaryFamilyJet.family_mod_four c')

/-- Modulo m³ the actual equivalence matches only the initial X-square.
Its two approximations are an arbitrary chosen scalar and linear form,
required merely to have the certified same initial coefficients. -/
theorem quadratic_contact_reduction [CharZero K]
    {φ : S K →ₐ[K] S K} (hφ : OrdinaryPreserving φ)
    {u x₁ : S K} {u₀ c c' : K}
    (hu : u-C u₀ ∈ m) (hx : φ 𝕏-x₁ ∈ m^2)
    (he : u*φ (H_c c)-H_c c' ∈ m^23) :
    C u₀*x₁^2-𝕏^2 ∈ m^3 := by
  have hX := hφ _ (coordinate_mem x)
  have hY := hφ _ (coordinate_mem y)
  have hZ := hφ _ (coordinate_mem z)
  have hL := Ideal.pow_le_pow_right (I:=m) (by decide : 3≤4) (actual_contact_four hφ he)
  have hquad : u*(φ 𝕏)^2-𝕏^2 ∈ m^3 := by
    have hEq : u*(φ 𝕏)^2-𝕏^2 =
        (u*((φ 𝕏)^2+φ 𝕐*(φ ℤz)^2)-(𝕏^2+𝕐*ℤz^2)) -
        u*(φ 𝕐*(φ ℤz)^2)+𝕐*ℤz^2 := by ring
    rw [hEq]
    exact Ideal.add_mem _ (Ideal.sub_mem _ hL (Ideal.mul_mem_left _ _ (cubic_mem hY hZ)))
      (cubic_mem (coordinate_mem y) (coordinate_mem z))
  have hup : (u-C u₀)*(φ 𝕏)^2 ∈ m^3 := mul_levels (mem_one hu) (Ideal.pow_mem_pow hX 2)
  have hxp := Ideal.mul_mem_left _ (C u₀) (square_near hX hx)
  have hf : C u₀*x₁^2-𝕏^2 =
      (u*(φ 𝕏)^2-𝕏^2) - (u-C u₀)*(φ 𝕏)^2 - C u₀*((φ 𝕏)^2-x₁^2) := by ring
  rw [hf]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ hquad hup) hxp

theorem cubic_change {u u₀ a b a₁ b₁ : S K}
    (hu : u-u₀ ∈ m) (ha : a ∈ m) (hb : b ∈ m)
    (ha₁ : a-a₁ ∈ m^2) (hb₁ : b-b₁ ∈ m^2) :
    u*a*b^2-u₀*a₁*b₁^2 ∈ m^4 := by
  have hEq : u*a*b^2-u₀*a₁*b₁^2 =
      (u-u₀)*(a*b^2) + u₀*((a-a₁)*b^2) + u₀*(a₁*(b^2-b₁^2)) := by ring
  rw [hEq]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (mul_levels (mem_one hu) (cubic_mem ha hb))
    (Ideal.mul_mem_left _ _ (mul_levels ha₁ (Ideal.pow_mem_pow hb 2))))
    (Ideal.mul_mem_left _ _ (mul_levels (mem_one (mem_of_near_one ha ha₁)) (square_near hb hb₁)))

/-- After projecting away X, its transformed square is in m⁴, since
the independently computed linear part of φ(X) was a multiple of X.
The residue is exactly the projected cubic expression. -/
theorem cubic_contact_reduction [CharZero K]
    {φ κ : S K →ₐ[K] S K} (hφ : OrdinaryPreserving φ) (hκ : OrdinaryPreserving κ)
    (hkx : κ 𝕏=0) (hky : κ 𝕐=𝕐) (hkz : κ ℤz=ℤz)
    {u y₁ z₁ : S K} {u₀ D c c' : K}
    (hu : u-C u₀ ∈ m) (hx : φ 𝕏-C D*𝕏 ∈ m^2)
    (hy : φ 𝕐-y₁ ∈ m^2) (hz : φ ℤz-z₁ ∈ m^2)
    (he : u*φ (H_c c)-H_c c' ∈ m^23) :
    C u₀*κ y₁*(κ z₁)^2 - 𝕐*ℤz^2 ∈ m^4 := by
  have hM := map_mpow hκ (actual_contact_four hφ he)
  simp only [map_sub,map_add,map_mul,map_pow,hkx,hky,hkz,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hM
  have hX := map_mpow hκ hx
  simp only [map_sub,map_mul,hkx,mul_zero,sub_zero] at hX
  have hXsq : (κ (φ 𝕏))^2 ∈ m^4 := by
    have h := Ideal.pow_mem_pow hX 2
    rwa [← pow_mul] at h
  have hU := hκ _ hu
  have hC : κ (C u₀) = C u₀ := κ.commutes u₀
  rw [map_sub,hC] at hU
  have hY := map_mpow hκ hy
  have hZ := map_mpow hκ hz
  rw [map_sub] at hY hZ
  have hdiff := cubic_change hU (hκ _ (hφ _ (coordinate_mem y)))
    (hκ _ (hφ _ (coordinate_mem z))) hY hZ
  have hEq : C u₀*κ y₁*(κ z₁)^2-𝕐*ℤz^2 =
      (κ u*((κ (φ 𝕏))^2+κ (φ 𝕐)*(κ (φ ℤz))^2)-𝕐*ℤz^2) -
      κ u*(κ (φ 𝕏))^2 - (κ u*κ (φ 𝕐)*(κ (φ ℤz))^2-C u₀*κ y₁*(κ z₁)^2) := by ring
  rw [hEq]
  exact Ideal.sub_mem _ (Ideal.sub_mem _ hM (Ideal.mul_mem_left _ _ hXsq)) hdiff

end OrdinaryContactJets
end HigherReconstruction.D5Contact.Formal

