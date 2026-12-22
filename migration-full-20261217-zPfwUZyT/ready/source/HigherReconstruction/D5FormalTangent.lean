import HigherReconstruction.D5JacobianJet
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# Linear jet of a genuine invertible formal substitution

The first coefficient formula is proved on all complete series by the
substitution coefficient theorem. It constructs the needed left inverse
from a genuine inverse substitution, not from an invertibility claim
about an unrelated matrix.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal
namespace Singular

open MvPowerSeries (C X)
open V
open scoped BigOperators
variable {K : Type*} [Field K]
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)
set_option maxRecDepth 8192

def subAt (a : V → S K) (h : ∀ j, MvPowerSeries.constantCoeff (a j)=0) : S K →ₐ[K] S K :=
  MvPowerSeries.substAlgHom (MvPowerSeries.hasSubst_of_constantCoeff_zero h)

theorem subAt_X (a : V → S K) (h : ∀ j, MvPowerSeries.constantCoeff (a j)=0) (j : V) :
    subAt a h (X j) = a j :=
  MvPowerSeries.substAlgHom_X (MvPowerSeries.hasSubst_of_constantCoeff_zero h) j

theorem weightedOrder_power_ge (w : V → ℕ) (a : S K) (p n : ℕ)
    (ha : (p:ℕ∞)≤MvPowerSeries.weightedOrder w a) :
    ((p*n:ℕ):ℕ∞)≤MvPowerSeries.weightedOrder w (a^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ,ENat.coe_add]
    exact (add_le_add ih ha).trans (MvPowerSeries.le_weightedOrder_mul w)

theorem weightedOrder_prod_subst_ge (w : V → ℕ) (a : V → S K)
    (ha : ∀ j, (w j:ℕ∞)≤MvPowerSeries.weightedOrder w (a j)) (d : Exp) :
    ((Finsupp.weight w d:ℕ):ℕ∞) ≤
      MvPowerSeries.weightedOrder w (d.prod fun j n => (a j)^n) := by
  rw [Finsupp.weight_apply]
  unfold Finsupp.sum Finsupp.prod
  simp only [nsmul_eq_mul,Nat.cast_sum,mul_comm]
  exact (Finset.sum_le_sum (fun j _ => weightedOrder_power_ge w (a j) (w j) (d j) (ha j))).trans
    (MvPowerSeries.le_weightedOrder_prod w _ _)

theorem order_one_le_of_const_zero (f : S K) (hf : MvPowerSeries.constantCoeff f=0) :
    (1:ℕ∞)≤MvPowerSeries.order f := by
  apply MvPowerSeries.nat_le_order (n := 1)
  intro d hd
  have h : d=0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
  rw [h,MvPowerSeries.coeff_zero_eq_constantCoeff,hf]

theorem degree_one_single (d : Exp) (hd : d.degree=1) :
    ∃ j : V, d = Finsupp.single j 1 := by
  have he : d t+d y+d z+d x=1 := by
    have h := (Finsupp.degree_eq_sum d).trans (sum_V (fun j => d j))
    exact h.symm.trans hd
  have hf : (d t=1 ∧ d y=0 ∧ d z=0 ∧ d x=0) ∨
      (d t=0 ∧ d y=1 ∧ d z=0 ∧ d x=0) ∨
      (d t=0 ∧ d y=0 ∧ d z=1 ∧ d x=0) ∨
      (d t=0 ∧ d y=0 ∧ d z=0 ∧ d x=1) := by omega
  rcases hf with h|h|h|h
  · exact ⟨t,Finsupp.ext (by intro j; cases j <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2])⟩
  · exact ⟨y,Finsupp.ext (by intro j; cases j <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2])⟩
  · exact ⟨z,Finsupp.ext (by intro j; cases j <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2])⟩
  · exact ⟨x,Finsupp.ext (by intro j; cases j <;> simp [h.1,h.2.1,h.2.2.1,h.2.2.2])⟩

theorem linear_subst_term_zero (a : V → S K) (h : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (i : V) (d : Exp) (hd : ∀ j : V, d ≠ Finsupp.single j 1) :
    MvPowerSeries.coeff (Finsupp.single i 1) (d.prod fun j n => (a j)^n)=0 := by
  by_cases h0 : d.degree=0
  · rw [(Finsupp.degree_eq_zero_iff d).mp h0]
    simp [MvPowerSeries.coeff_one]
  have h1 : d.degree≠1 := fun he =>
    let ⟨j,hj⟩ := degree_one_single d he
    hd j hj
  have he : (2:ℕ∞)≤MvPowerSeries.order (d.prod fun j n => (a j)^n) := by
    have hh := weightedOrder_prod_subst_ge (fun _ => 1) a (fun j =>
      order_one_le_of_const_zero _ (h j)) d
    rw [← Finsupp.degree_eq_weight_one] at hh
    exact (ENat.coe_le_coe.mpr (show 2≤d.degree by omega)).trans hh
  apply MvPowerSeries.coeff_of_lt_order
  simp only [Finsupp.degree_single,Nat.cast_one]
  exact (by decide : (1:ℕ∞)<2).trans_le he

/-- Exact chain rule for coefficients of degree one under an arbitrary
zero-constant substitution, including on infinite input series. -/
theorem linear_coeff_subAt (a : V → S K) (h : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (f : S K) (i : V) :
    MvPowerSeries.coeff (Finsupp.single i 1) (subAt a h f) =
      ∑ j : V, (MvPowerSeries.coeff (Finsupp.single i 1) (a j)) *
        MvPowerSeries.coeff (Finsupp.single j 1) f := by
  unfold subAt
  rw [MvPowerSeries.substAlgHom_apply,MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero h)]
  let U : Finset Exp := Finset.univ.image (fun j : V => Finsupp.single j 1)
  have hS : Function.support (fun d : Exp => MvPowerSeries.coeff d f •
      MvPowerSeries.coeff (Finsupp.single i 1) (d.prod fun j n => (a j)^n)) ⊆ (U : Set Exp) := by
    intro d hd
    by_contra he
    have hn (j : V) : d ≠ Finsupp.single j 1 := by
      intro hh
      exact he (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hh.symm⟩)
    apply hd
    change MvPowerSeries.coeff d f • MvPowerSeries.coeff (Finsupp.single i 1)
      (d.prod fun j n => (a j)^n) = 0
    rw [linear_subst_term_zero a h i d hn,smul_zero]
  rw [finsum_eq_sum_of_support_subset _ hS]
  unfold U
  rw [Finset.sum_image (Finsupp.single_left_injective (one_ne_zero : (1:ℕ)≠0)).injOn]
  apply Finset.sum_congr rfl
  intro j _
  have he : (Finsupp.single j (1:ℕ)).prod (fun k n => (a k)^n) = a j := by
    rw [Finsupp.prod_single_index (a := j) (h := fun k n => (a k)^n) (by simp),pow_one]
  rw [he,smul_eq_mul,mul_comm]

/-- Construct the actual left-inverse matrix from the inverse
substitution on the coordinates. -/
theorem leftJet_of_inverse (φ : S K →ₐ[K] S K) (b : V → S K)
    (hb : ∀ j, MvPowerSeries.constantCoeff (b j)=0)
    (hinv : ∀ j, subAt b hb (φ (X j)) = X j) :
    leftInvertibleJet φ := by
  refine ⟨fun i k => MvPowerSeries.coeff (Finsupp.single i 1) (b k),?_⟩
  intro i j
  have h := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) (hinv j)
  rw [linear_coeff_subAt,MvPowerSeries.coeff_X] at h
  simpa only [linearJet,Finsupp.single_left_inj (one_ne_zero : (1:ℕ)≠0),eq_comm] using h

theorem barred_t_order_one [CharZero K] (φ : S K →ₐ[K] S K) (c' : K)
    (h0 : MvPowerSeries.constantCoeff (φ 𝕋)=0)
    (h1 : linearJet φ t t ≠ 0) : (singSection c' (φ 𝕋)).order=1 := by
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [section_coeff_low c' 1 (by decide)]
    exact h1
  · intro i hi
    have he : i=0 := by omega
    rw [he,section_coeff_low c' 0 (by decide),Finsupp.single_zero,MvPowerSeries.coeff_zero_eq_constantCoeff,h0]

/-- Actual ordinary contact plus an inverse formal substitution and a
nonzero t coefficient gives φ(Y) of weight at least four. This theorem
does not derive the t coefficient from the lowest-degree flags. -/
theorem Y_weight_four_of_inverse [CharZero K] {u : S K} (hu : IsUnit u)
    (a b : V → S K) (ha : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (hb : ∀ j, MvPowerSeries.constantCoeff (b j)=0)
    (hinv : ∀ j, subAt b hb (subAt a ha (X j)) = X j)
    (ht : linearJet (subAt a ha) t t ≠ 0) {c c' : K}
    (he : u*subAt a ha (H_c c)-H_c c' ∈ (ordinary K)^23) :
    subAt a ha 𝕐 ∈ W 4 := by
  apply Y_weight_four_of_contact hu (leftJet_of_inverse _ _ hb hinv) _ he
  exact barred_t_order_one _ c' (by rw [subAt_X]; exact ha _) ht


/-- The manuscript weights, extended as a monomial weight homomorphism. -/
def fundamentalWeight : V → ℕ
  | t => 1 | y => 4 | z => 6 | x => 8

theorem weight_spec (d : Exp) : Finsupp.weight fundamentalWeight d = wt d := by
  calc
    _ = Finsupp.weight fundamentalWeight (exponent (readExp d)) :=
        congrArg (Finsupp.weight fundamentalWeight) (exponent_read d).symm
    _ = _ := by
      simp [exponent, Finsupp.weight_single, fundamentalWeight, wt, weight]
      omega

/-- The actual complete substitution preserves the whole filtration
if its four images have the required weights. This uses the explicit
coefficient formula on all input series, not continuity as a black box. -/
theorem preserves_of_coordinate_weights (a : V → S K)
    (h : ∀ j, MvPowerSeries.constantCoeff (a j)=0)
    (hw : ∀ j, a j ∈ W (fundamentalWeight j)) : Leading.Preserves (subAt a h) := by
  have hA (j : V) : (fundamentalWeight j:ℕ∞) ≤
      (a j).weightedOrder fundamentalWeight := by
    apply MvPowerSeries.nat_le_weightedOrder fundamentalWeight
    intro i hi
    exact hw j i (by rwa [weight_spec] at hi)
  intro n f hf i hi
  unfold subAt
  rw [MvPowerSeries.substAlgHom_apply,MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero h)]
  have hz (d : Exp) : MvPowerSeries.coeff d f •
      MvPowerSeries.coeff i (d.prod fun j r => (a j)^r) = 0 := by
    by_cases hd : wt d<n
    · rw [hf d hd,zero_smul]
    · have he : ((Finsupp.weight fundamentalWeight i:ℕ):ℕ∞) <
          MvPowerSeries.weightedOrder fundamentalWeight (d.prod fun j r => (a j)^r) := by
        apply lt_of_lt_of_le _ (weightedOrder_prod_subst_ge fundamentalWeight a hA d)
        rw [weight_spec,weight_spec,ENat.coe_lt_coe]
        omega
      rw [MvPowerSeries.coeff_eq_zero_of_lt_weightedOrder fundamentalWeight he,smul_zero]
  rw [finsum_eq_single _ (0 : Exp) (fun d _ => hz d),hz]

theorem ordinary_le_weight_one : ordinary K ≤ W 1 := by
  rw [ordinary,Ideal.span_le]
  rintro a ⟨j,rfl⟩
  change X j ∈ W 1
  cases j
  · exact Leading.var_t_weight.le
  · exact W_anti (by decide : 1≤4) Leading.var_y_weight.le
  · exact W_anti (by decide : 1≤6) Leading.var_z_weight.le
  · exact W_anti (by decide : 1≤8) Leading.var_x_weight.le

/-- Ordinary jet error implies the same weighted cutoff for these
positive weights, even before preservation by the substitution. -/
theorem ordinary_pow_le_weight (n : ℕ) : (ordinary K)^n ≤ W n := by
  induction n with
  | zero => intro f _ i hi; omega
  | succ n ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro f hf g hg
    exact W_mul (ih hf) (ordinary_le_weight_one hg)

end Singular
end HigherReconstruction.D5Contact.Formal

