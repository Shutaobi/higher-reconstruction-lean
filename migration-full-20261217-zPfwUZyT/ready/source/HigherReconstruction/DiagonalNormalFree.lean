import HigherReconstruction.DiagonalNormalCell
import HigherReconstruction.DiagonalNormalActions
import HigherReconstruction.ContactBarColorEvaluation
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
namespace Cell

def prune (m : Cell I (n+1)) (c : Option I) (h : 0 < m.count c) : Cell I n :=
  ⟨Function.update m.count c (m.count c - 1),by
    constructor
    · by_cases g : none = c
      · rw [g,Function.update_self,← g]
        have e := m.once
        omega
      · rw [Function.update_of_ne g];exact m.once
    · have e : ∀ j : Option I,
          Function.update m.count c (m.count c - 1) j + (if j=c then 1 else 0) = m.count j := by
        intro j
        by_cases u : j=c
        · rw [u,Function.update_self,if_pos rfl]
          omega
        · rw [Function.update_of_ne u,if_neg u,add_zero]
      have g := Finset.sum_congr (s₁:=univ) (s₂:=univ) rfl (fun j _ => e j)
      rw [Finset.sum_add_distrib,m.size,Finset.sum_ite_eq',if_pos (mem_univ c)] at g
      exact Nat.add_right_cancel g⟩

variable (m : Cell I (n+1)) (c : Option I)

theorem prune_count (h : 0 < m.count c) :
    (m.prune c h).count = Function.update m.count c (m.count c-1) := rfl

theorem prune_word {p : Fin (n+1)} (hp : m.word p = c) (h : 0 < m.count c) :
    countColor (deleteFirst m.word p) = (m.prune c h).count := by
  rw [count_delete,m.prune_count,hp,funext m.card]

theorem divided_unique (t : Cell I n) (w : Fin n → Option I) (h : countColor w = t.count)
    (f : Option I → A) : divided (k:=k) w f = divided t.word f := by
  obtain ⟨π,rfl⟩ := t.permutes w h
  exact divided_rename _ _ _

theorem divided_delete {p : Fin (n+1)} (hp : m.word p = c)
    (h : 0 < m.count c) (f : Option I → A) :
    divided (k:=k) (deleteFirst m.word p) f = divided (m.prune c h).word f :=
  divided_unique (m.prune c h) (deleteFirst m.word p) (m.prune_word c hp h) f

#print axioms prune_count
#print axioms prune_word
#print axioms divided_delete
end Cell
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
variable {I : Type} [Fintype I]

abbrev Space (k A I : Type) [Field k] [Ring A] [Algebra k A] [Fintype I] (n : ℕ) :=
  Cell I n →₀ (A ⊗[k] A)

def single (m : Cell I n) (a b : A) : Space k A I n :=
  Finsupp.single m (a ⊗ₜ[k] b)

def extend {W : Type} [AddCommGroup W] [Module k W]
    (f : Cell I n → (A ⊗[k] A) →ₗ[k] W) : Space k A I n →ₗ[k] W :=
  Finsupp.lsum k f

theorem extend_single {W : Type} [AddCommGroup W] [Module k W]
    (f : Cell I n → (A ⊗[k] A) →ₗ[k] W) (m : Cell I n) (a b : A) :
    extend f (single m a b) = f m (a ⊗ₜ[k] b) := by
  rw [extend,single,Finsupp.lsum_single]

theorem space_ext {W : Type} [AddCommGroup W] [Module k W]
    {f g : Space k A I n →ₗ[k] W}
    (h : ∀ (m : Cell I n) (a b : A), f (single m a b) = g (single m a b)) : f=g := by
  refine Finsupp.lhom_ext fun m z => ?_
  have e : f.comp (Finsupp.lsingle m) = g.comp (Finsupp.lsingle m) :=
    TensorProduct.ext' (h m)
  exact LinearMap.congr_fun e z

/-- Extension from the generator 1⊗1 with literal outer coefficients. -/
def put (w : Word k A n) : (A ⊗[k] A) →ₗ[k] Outer k A n :=
  (TensorProduct.mk k (Word k A n) A w).lTensor A

theorem put_apply (w : Word k A n) (a b : A) :
    put w (a ⊗ₜ[k] b) = outer a w b := by rw [put,LinearMap.lTensor_tmul];rfl

variable [DecidableEq I]

def compare (v : Option I → A) (n : ℕ) : Space k A I n →ₗ[k] Outer k A n :=
  extend (fun m => put (divided m.word v))

theorem compare_single (v : Option I → A) (m : Cell I n) (a b : A) :
    compare (k:=k) v n (single m a b) = outer a (divided m.word v) b := by
  rw [compare,extend_single,put_apply]

def actL (n : ℕ) (a : A) : Space k A I n →ₗ[k] Space k A I n :=
  extend fun m => (Finsupp.lsingle m).comp ((LinearMap.mul k A a).rTensor A)

def actR (n : ℕ) (b : A) : Space k A I n →ₗ[k] Space k A I n :=
  extend fun m => (Finsupp.lsingle m).comp (((LinearMap.mul k A).flip b).lTensor A)

omit [DecidableEq I] in
theorem actL_single (m : Cell I n) (a b x : A) :
    actL (k:=k) n x (single m a b) = single m (x*a) b := by
  rw [actL,extend_single,LinearMap.comp_apply,LinearMap.rTensor_tmul]
  rfl

omit [DecidableEq I] in
theorem actR_single (m : Cell I n) (a b x : A) :
    actR (k:=k) n x (single m a b) = single m a (b*x) := by
  rw [actR,extend_single,LinearMap.comp_apply,LinearMap.lTensor_tmul]
  rfl

theorem compare_left (v : Option I → A) (x : A) (z : Space k A I n) :
    compare v n (actL n x z) = left n x (compare v n z) := by
  suffices e : (compare (k:=k) v n).comp (actL n x) = (left n x).comp (compare v n) from
    LinearMap.congr_fun e z
  refine space_ext fun m a b => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,actL_single,compare_single,compare_single]
  change outer _ _ _ = ((LinearMap.mul k A x).rTensor _) _
  rw [outer,outer,LinearMap.rTensor_tmul]
  rfl

theorem compare_right (v : Option I → A) (x : A) (z : Space k A I n) :
    compare v n (actR n x z) = right n x (compare v n z) := by
  suffices e : (compare (k:=k) v n).comp (actR n x) = (right n x).comp (compare v n) from
    LinearMap.congr_fun e z
  refine space_ext fun m a b => ?_
  rw [LinearMap.comp_apply,LinearMap.comp_apply,actR_single,compare_single,compare_single,
    outer,right,outer,LinearMap.lTensor_tmul,LinearMap.lTensor_tmul]
  rfl

#print axioms space_ext
#print axioms compare_left
#print axioms compare_right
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

/-- Remaining period count. Only the even axis has odd suspended degree. -/
def τ (m : Cell I (n+1)) (c : Option I) : k :=
  parity k ((m.count none : ℤ) - if c = none then 1 else 0)

def coeff (σ : A →ₐ[k] A) (x : A) (t : k) : (A ⊗[k] A) →ₗ[k] A ⊗[k] A :=
  (((LinearMap.mul k A).flip x).comp σ.toLinearMap).rTensor A -
    t • TensorProduct.map σ.toLinearMap (LinearMap.mul k A x)

theorem coeff_apply (σ : A →ₐ[k] A) (x a b : A) (t : k) :
    coeff σ x t (a ⊗ₜ[k] b) =
      (σ a * x) ⊗ₜ[k] b - t • (σ a ⊗ₜ[k] (x*b)) := by
  rw [coeff,LinearMap.sub_apply,LinearMap.rTensor_tmul,LinearMap.smul_apply,TensorProduct.map_tmul]
  rfl

variable (σ : A →ₐ[k] A) (v : Option I → A)

def lower (m : Cell I (n+1)) (c : Option I) : (A ⊗[k] A) →ₗ[k] Space k A I n :=
  if h : 0 < m.count c then (Finsupp.lsingle (m.prune c h)).comp (coeff σ (v c) (τ m c)) else 0

def D (n : ℕ) : Space k A I (n+1) →ₗ[k] Space k A I n :=
  extend fun m => ∑ c, lower σ v m c

theorem lower_apply (m : Cell I (n+1)) (c : Option I) (h : 0 < m.count c) (a b : A) :
    lower σ v m c (a ⊗ₜ[k] b) =
      single (m.prune c h) (σ a * v c) b - τ (k:=k) m c • single (k:=k) (m.prune c h) (σ a) (v c * b) := by
  rw [lower,dif_pos h,LinearMap.comp_apply,coeff_apply,map_sub,map_smul]
  rfl

theorem D_apply (m : Cell I (n+1)) (a b : A) :
    D σ v n (single m a b) = ∑ c, lower σ v m c (a ⊗ₜ[k] b) := by
  rw [D,extend_single,LinearMap.sum_apply]

def mult (n : ℕ) : Space k A I n →ₗ[k] A := extend (fun _ => LinearMap.mul' k A)

omit [DecidableEq I] in
theorem mult_apply (m : Cell I n) (a b : A) :
    mult (k:=k) n (single m a b) = a*b := by rw [mult,extend_single];rfl

#print axioms coeff_apply
#print axioms lower_apply
#print axioms D_apply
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

variable [CharZero k] (v : Option I → A) (test : Option I → Aug k A →ₗ[k] k)
    (dual : ∀ c d, test c (norm (v d)) = if c=d then 1 else 0)

def extract (m : Cell I n) : Outer k A n →ₗ[k] A ⊗[k] A :=
  ((TensorProduct.lid k A).toLinearMap.comp ((coordinate test m.word).rTensor A)).lTensor A

omit [CharZero k] [DecidableEq I] in
theorem extract_apply (m : Cell I n) (a b : A) (w : Word k A n) :
    extract test m (outer a w b) = a ⊗ₜ[k] (coordinate test m.word w • b) := by
  rw [extract,outer,LinearMap.lTensor_tmul,LinearMap.comp_apply,LinearMap.rTensor_tmul,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]

include dual in
theorem extract_compare (m : Cell I n) (z : Space k A I n) :
    extract test m (compare v n z) = z m := by
  classical
  suffices e : (extract test m).comp (compare v n) =
      Finsupp.lapply m from LinearMap.congr_fun e z
  refine space_ext fun t a b => ?_
  rw [LinearMap.comp_apply,compare_single,extract_apply]
  change _ = Finsupp.single t (a ⊗ₜ[k] b) m
  by_cases h : m=t
  · subst t
    rw [coordinate_divided_self test v m.word dual,one_smul,Finsupp.single_eq_same]
  · have h' : ∀ π : Equiv.Perm (Fin n), m.word ≠ t.word ∘ π := by
      intro π eq
      apply h
      apply Cell.ext
      rw [← funext m.card,← funext t.card,eq,countColor_rename]
    rw [coordinate_divided_other test v _ _ dual h',zero_smul,TensorProduct.tmul_zero,
      Finsupp.single_eq_of_ne h]

include dual in
theorem injective (n : ℕ) : Function.Injective (compare (k:=k) v n) := by
  intro x y h
  apply Finsupp.ext
  intro m
  exact (extract_compare v test dual m x).symm.trans
    ((congrArg (extract test m) h).trans (extract_compare v test dual m y))

#print axioms extract_compare
#print axioms injective
end Small
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
