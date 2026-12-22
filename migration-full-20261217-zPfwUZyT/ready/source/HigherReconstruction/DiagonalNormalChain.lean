import HigherReconstruction.DiagonalNormalFree
import HigherReconstruction.DiagonalNormalExact
import HigherReconstruction.DiagonalNormalDegree
import HigherReconstruction.DiagonalNormalEven
import HigherReconstruction.ContactHKRPeriodSign
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

variable (σ : A →ₐ[k] A) (v : Option I → A)

theorem left_outer (x a b : A) (w : Word k A n) :
    left n x (outer a w b) = outer (x*a) w b := by
  change ((LinearMap.mul k A x).rTensor _) (a ⊗ₜ[k] (w ⊗ₜ[k] b)) = _
  rw [LinearMap.rTensor_tmul]
  rfl

theorem right_outer (x a b : A) (w : Word k A n) :
    right n x (outer a w b) = outer a w (b*x) := by
  rw [right,outer,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
  rfl

theorem compare_lower (m : Cell I (n+1)) (c : Option I) (a b : A) :
    compare v n (lower σ v m c (a ⊗ₜ[k] b)) =
      left n (σ a) (right n b
        (weightedRest (k:=k) m.word (leftFace (k:=k) v) c -
          τ (k:=k) m c • weightedRest (k:=k) m.word (rightFace (k:=k) v) c)) := by
  by_cases h : 0 < m.count c
  · obtain ⟨p,hp⟩ := m.exists_at c h
    subst c
    rw [lower_apply σ v m _ h, map_sub,map_smul,compare_single,compare_single,
      weighted_left_delete,weighted_right_delete,m.divided_delete _ rfl h,
      map_sub,map_smul,right_outer,right_outer,one_mul,map_sub,map_smul,left_outer,left_outer,
      mul_one]
  · have u : ¬ 0 < countColor m.word c := by rwa [m.card]
    rw [lower,dif_neg h,LinearMap.zero_apply,map_zero,weightedRest,weightedRest,
      if_neg u,if_neg u,smul_zero,sub_zero,map_zero,map_zero]

theorem chain
    (unit : ∀ m : Cell I (n+1),
      delta σ n (outer 1 (divided m.word v) 1) =
        (∑ c : Option I, weightedRest (k:=k) m.word (leftFace (k:=k) v) c) -
          (∑ c : Option I, τ (k:=k) m c • weightedRest (k:=k) m.word (rightFace (k:=k) v) c))
    (z : Space k A I (n+1)) :
    delta σ n (compare v (n+1) z) = compare v n (D σ v n z) := by
  suffices e : (delta σ n).comp (compare v (n+1)) = (compare v n).comp (D σ v n) from
    LinearMap.congr_fun e z
  refine space_ext fun m a b => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,D_apply,map_sum]
  have L : compare (k:=k) v (n+1) (single m a b) =
      left (n+1) a (right (n+1) b (outer 1 (divided m.word v) 1)) := by
    rw [compare_single,right_outer,left_outer,mul_one,one_mul]
  rw [L,d_left,d_right,unit,← Finset.sum_sub_distrib,map_sum,map_sum]
  exact sum_congr rfl fun c _ => (compare_lower σ v m c a b).symm

#print axioms compare_lower
#print axioms chain
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

namespace Small
variable {I : Type} [Fintype I] [DecidableEq I]

variable (P : Pieces k A) {p q r s : ℤ} {a b : A}

def grade (n : ℕ) (p : ℤ) : Submodule k (Space k A I n) :=
  Submodule.span k
    {z | ∃ (m : Cell I n) (x y : A) (u t : ℤ), x ∈ P.G u ∧ y ∈ P.G t ∧
      u + (m.count none : ℤ) + t = p ∧ z = single m x y}

omit [DecidableEq I] in
theorem single_grade (m : Cell I n) (ha : a ∈ P.G r) (hb : b ∈ P.G s)
    (eq : r+(m.count none:ℤ)+s=p) : single m a b ∈ grade P n p :=
  Submodule.subset_span ⟨m,a,b,r,s,ha,hb,eq,rfl⟩

omit [DecidableEq I] in
theorem bySingle {W : Type} [AddCommGroup W] [Module k W]
    (f : Space k A I n →ₗ[k] W) (Q : Submodule k W) {z : Space k A I n}
    (h : z ∈ grade P n p)
    (on : ∀ (m : Cell I n) (a b : A) (r s : ℤ), a ∈ P.G r → b ∈ P.G s →
      r+(m.count none:ℤ)+s=p → f (single m a b) ∈ Q) : f z ∈ Q := by
  suffices L : grade P n p ≤ Q.comap f from L h
  apply Submodule.span_le.mpr
  rintro _ ⟨m,x,y,u,t,hx,hy,eq,rfl⟩
  exact on m x y u t hx hy eq

omit [DecidableEq I] in
theorem actL_grade (ha : a ∈ P.G r) {z : Space k A I n} (h : z ∈ grade P n p)
    (eq : r+p=q) : actL n a z ∈ grade P n q := by
  refine bySingle P _ _ h ?_
  intro m x y u t hx hy he
  rw [actL_single]
  exact single_grade P m (P.times ha hx) hy (by omega)

omit [DecidableEq I] in
theorem actR_grade (ha : a ∈ P.G r) {z : Space k A I n} (h : z ∈ grade P n p)
    (eq : p+r=q) : actR n a z ∈ grade P n q := by
  refine bySingle P _ _ h ?_
  intro m x y u t hx hy he
  rw [actR_single]
  exact single_grade P m hx (P.times hy ha) (by omega)

theorem depth_prune (m : Cell I (n+1)) (c : Option I) (h : 0 < m.count c) :
    ((m.prune c h).count none : ℤ) =
      (m.count none : ℤ) - (if c=none then 1 else 0) := by
  rw [m.prune_count]
  by_cases e : c=none
  · subst c
    rw [Function.update_self,if_pos rfl]
    omega
  · rw [Function.update_of_ne (Ne.symm e),if_neg e,sub_zero]

variable (v : Option I → A)
    (hv : ∀ c, v c ∈ P.G ((if c=none then 1 else 0)+1))

include hv in
theorem differential_grade {z : Space k A I (n+1)} (h : z ∈ grade P (n+1) p)
    (eq : p+1=q) : D P.sign v n z ∈ grade P n q := by
  refine bySingle P _ _ h ?_
  intro m x y u t hx hy he
  rw [D_apply]
  refine Submodule.sum_mem _ fun c _ => ?_
  by_cases hc : 0 < m.count c
  · rw [lower_apply _ _ _ _ hc]
    have hc' := depth_prune m c hc
    refine Submodule.sub_mem _ (single_grade P _ (P.times (P.sign_grade hx) (hv c))
      hy (by omega)) (Submodule.smul_mem _ _ ?_)
    exact single_grade P _ (P.sign_grade hx) (P.times (hv c) hy) (by omega)
  · rw [lower,dif_neg hc,LinearMap.zero_apply]
    exact Submodule.zero_mem _

include hv in
theorem compare_grade {z : Space k A I n} (h : z ∈ grade P n p) :
    compare v n z ∈ P.grade n p := by
  refine bySingle P _ _ h ?_
  intro m x y u t hx hy he
  rw [compare_single,← outerSlot_apply,divided,map_smul,map_sum]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun π _ => ?_)
  let g (i : Fin n) : ℤ := if (m.word ∘ π) i = none then 1 else 0
  refine P.atom (v:=v ∘ m.word ∘ π) (e:=fun i => g i + 1) hx (fun i => hv (m.word (π i))) hy ?_
  have e : width (fun i => g i + 1) = (m.count none:ℤ) := by
    simp only [width,add_sub_cancel_right,g]
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    change (countColor (m.word ∘ π) none : ℤ) = _
    rw [countColor_rename,m.card]
  rwa [e]

#print axioms depth_prune
#print axioms differential_grade
#print axioms compare_grade
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

open HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.FormalDiagonalHessian
namespace Small
variable {I : Type} [Fintype I] [DecidableEq I] [CharZero k]

abbrev ModuleAt (k I : Type) [Field k] [Fintype I] (n : ℕ) := Space k (Exterior k I) I n

def derivative (k I : Type) [Field k] [Fintype I] [DecidableEq I] [CharZero k] (n : ℕ) : ModuleAt k I (n+1) →ₗ[k] ModuleAt k I n :=
  D (evenBar k I).sign (axis k) n

def shuffle (k I : Type) [Field k] [Fintype I] [DecidableEq I] (n : ℕ) : ModuleAt k I n →ₗ[k] Outer k (Exterior k I) n :=
  compare (axis k) n


theorem axis_grade (c : Option I) :
    axis k c ∈ (evenBar k I).G ((if c=none then 1 else 0)+1) := by
  rw [← axis_suspended,sub_add_cancel]
  exact even_axis c

theorem shuffle_mem {p : ℤ} {z : ModuleAt k I n} (h : z ∈ grade (evenBar k I) n p) :
    shuffle k I n z ∈ (evenBar k I).grade n p := compare_grade _ _ axis_grade h

theorem derivative_mem {p q : ℤ} {z : ModuleAt k I (n+1)}
    (h : z ∈ grade (evenBar k I) (n+1) p) (eq : p+1=q) :
    derivative k I n z ∈ grade (evenBar k I) n q :=
  differential_grade _ _ axis_grade h eq

theorem shuffle_d (z : ModuleAt k I (n+1)) :
    delta (evenBar k I).sign n (shuffle k I (n+1) z) =
      shuffle k I n (derivative k I n z) := by
  refine chain _ (axis k) ?_ z
  intro m
  rw [even_delta m.word m.unique]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  rw [prefixWeight,axis_sum_period,m.card,axis_suspended,τ]

omit [CharZero k] in
theorem shuffle_actions (a b : Exterior k I) (z : ModuleAt k I n) :
    shuffle k I n (actL n a (actR n b z)) =
      left n a (right n b (shuffle k I n z)) := by
  rw [shuffle,compare_left,compare_right]

omit [CharZero k] in
theorem shuffle_augment (z : ModuleAt k I 0) : epsilon (shuffle k I 0 z) = mult 0 z := by
  suffices e : epsilon.comp (shuffle k I 0) = mult 0 from LinearMap.congr_fun e z
  refine space_ext fun m a b => ?_
  rw [LinearMap.comp_apply,shuffle,compare_single,mult_apply]
  have e : divided m.word (axis k) = letterTensor (k:=k) (empty (Exterior k I)) := by
    have h : countColor m.word = 0 := by
      funext c
      simp [countColor]
    have f : ∀ π : Equiv.Perm (Fin 0), axis k ∘ m.word ∘ π = empty (Exterior k I) :=
      fun _ => Subsingleton.elim _ _
    simp only [divided,f,h,divisor,Pi.zero_apply,Nat.factorial_zero,Nat.cast_one,
      prod_const_one,inv_one,one_smul,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      one_nsmul]
  rw [e]
  exact epsilon_term a b _

#print axioms shuffle_mem
#print axioms derivative_mem
#print axioms shuffle_d
#print axioms shuffle_actions
#print axioms shuffle_augment
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
