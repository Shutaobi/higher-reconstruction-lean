import HigherReconstruction.D5GeoGradientIdeal
import HigherReconstruction.D5LowY

/-!
# Eliminating the formal parameter in the original family

The three slopes are arbitrary after solving for t. We compute
the whole substitution of H_c modulo the seventh power, not only
an order bound on a designated polynomial perturbation.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Surface
open Singular Chart
open MvPowerSeries (X C monomial)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)

local notation "𝔞" => vars K
local notation "𝕁" => jac (surf : Ring3 K)
local notation "𝕋" => (X V.t : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "𝕏" => (X V.x : S K)

local instance : Fintype V := Fintype.ofList [V.t,V.y,V.z,V.x] (by intro i; cases i <;> simp)
variable (a b d : K)

def hyper : V → Ring3 K
 | .t => C a * χ + C b * υ + C d * ζ
 | .x => χ
 | .y => υ
 | .z => ζ

omit [CharZero K] in
theorem hyper_subst : MvPowerSeries.HasSubst (hyper a b d) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i
  cases i <;> simp [hyper]

def cut : S K →ₐ[K] Ring3 K := MvPowerSeries.substAlgHom (hyper_subst a b d)

omit [CharZero K] in
theorem cut_X (i : V) : cut a b d (X i) = hyper a b d i :=
  MvPowerSeries.substAlgHom_X (hyper_subst a b d) i

omit [CharZero K] in
theorem cut_t : cut a b d 𝕋 ∈ 𝔞 := by
  rw [cut_X,hyper]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (coord _))
    (Ideal.mul_mem_left _ _ (coord _))) (Ideal.mul_mem_left _ _ (coord _))

variable (c : K)
omit [CharZero K] in
theorem each_root (q r s t u : ℤ) :
    cut a b d (rootCore C 𝕋 c q r s t u) ∈ 𝔞^2 := by
  rw [rootCore,map_mul,map_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow (cut_t a b d) _)

theorem all_roots (v : S K) (hv : v ∈ roots c) : cut a b d v ∈ 𝔞^2 := by
  rw [roots_core,orderedRoots] at hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl
  all_goals exact each_root _ _ _ _ _ _ _ _ _

omit [CharZero K] in
theorem elem_pow (l : List (S K)) (h : ∀ p ∈ l, cut a b d p ∈ 𝔞^2) (j : ℕ) :
    cut a b d (readEntry 0 (elemS l) j) ∈ 𝔞^(4*j) := by
  induction l generalizing j with
  | nil => cases j <;> simp [elemS,readEntry]
  | cons v l ih =>
    have ha := h v (by simp)
    have hl := ih (fun p hp => h p (by simp [hp]))
    let p := elemS l
    have he : readEntry 0 (elemS (v::l)) j =
        readEntry 0 p j + readEntry 0 (0 :: p.map ((v*v)*·)) j := by
      unfold elemS
      have hv := readEntry_zip (·+·) (0 : S K) (0 : S K) j (p ++ [0])
        (0 :: p.map ((v*v)*·)) (by simp)
      simp only [zero_add] at hv
      rw [readEntry_append (0 : S K) p j] at hv
      exact hv
    rw [he,map_add]
    apply Ideal.add_mem _ (hl j)
    cases j with
    | zero => simp [readEntry]
    | succ j =>
      have hh : readEntry 0 (0 :: p.map ((v*v)*·)) (j+1) =
          v*v * readEntry 0 p j := by
        change readEntry 0 (p.map ((v*v)*·)) j = _
        simpa only [mul_zero] using readEntry_map ((v*v)*·) 0 p j
      rw [hh,map_mul,map_mul,Nat.mul_succ,add_comm (4*j),pow_add,
        show (4:ℕ) = 2+2 from rfl,pow_add]
      exact Ideal.mul_mem_mul (Ideal.mul_mem_mul ha ha) (hl j)

theorem coeff_pow (j : ℕ) : cut a b d (E_c c j) ∈ 𝔞^(4*j) :=
  elem_pow a b d _ (all_roots a b d c) j

theorem product_pow : cut a b d (P_c c) ∈ 𝔞^10 := by
  rw [P_c,roots_core,orderedRoots]
  simp only [List.prod_cons,List.prod_nil,mul_one,map_mul]
  rw [show (10:ℕ) = 2+(2+(2+(2+2))) from rfl]
  simp only [pow_add]
  exact Ideal.mul_mem_mul (each_root _ _ _ _ _ _ _ _ _) (Ideal.mul_mem_mul
    (each_root _ _ _ _ _ _ _ _ _) (Ideal.mul_mem_mul (each_root _ _ _ _ _ _ _ _ _)
      (Ideal.mul_mem_mul (each_root _ _ _ _ _ _ _ _ _) (each_root _ _ _ _ _ _ _ _ _))))

theorem order_seven : cut a b d (H_c c) - surf ∈ 𝔞^7 := by
  let I := 𝔞^7
  have e₁ : cut a b d (E_c c 1) * υ^3 ∈ I := by
    change _ ∈ 𝔞^(4*1+3)
    rw [pow_add]
    exact Ideal.mul_mem_mul (coeff_pow a b d c 1) (Ideal.pow_mem_pow (coord _) _)
  have e₂ : cut a b d (E_c c 2) ∈ I :=
    (Ideal.pow_le_pow_right (by decide : 7 ≤ 4*2)) (coeff_pow a b d c 2)
  have e₃ : cut a b d (E_c c 3) ∈ I :=
    (Ideal.pow_le_pow_right (by decide : 7 ≤ 4*3)) (coeff_pow a b d c 3)
  have e₄ : cut a b d (E_c c 4) ∈ I :=
    (Ideal.pow_le_pow_right (by decide : 7 ≤ 4*4)) (coeff_pow a b d c 4)
  have hp : cut a b d (P_c c) ∈ I :=
    (Ideal.pow_le_pow_right (by decide : 7 ≤ 10)) (product_pow a b d c)
  have e : cut a b d (H_c c) - surf =
      2*ζ*cut a b d (P_c c) - cut a b d (E_c c 1)*υ^3 +
        cut a b d (E_c c 2)*υ^2 - cut a b d (E_c c 3)*υ + cut a b d (E_c c 4) := by
    simp only [H_c,G_c,E0,surf,map_ofNat,map_add,map_mul,map_sub,map_pow,map_one,cut_X,hyper]
    ring
  rw [e]
  exact I.add_mem (I.sub_mem (I.add_mem (I.sub_mem (I.mul_mem_left _ hp) e₁)
    (I.mul_mem_right _ e₂)) (I.mul_mem_right _ e₃)) e₄

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
