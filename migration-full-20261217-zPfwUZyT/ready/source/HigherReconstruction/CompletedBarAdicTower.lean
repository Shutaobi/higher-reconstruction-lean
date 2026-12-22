import HigherReconstruction.CompletedBarUnitLimit
import Mathlib.Algebra.Module.Torsion
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# The actual adic quotient tower in §6.1

The inputs are a commutative k-algebra R, an R-module N with its
compatible k-module structure, and an ideal I of R. The stages
are R/I^n and N/I^nN. Their algebra and module quotient maps,
and not independent bar maps, give the transitions.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarAdicTower

open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open scoped TensorProduct Pointwise

universe u

variable (k R N : Type u) [CommRing k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
variable (I : Ideal R)

abbrev ModulePower (n : ℕ) : Submodule R N := I ^ n • ⊤
abbrev RingQuot (n : ℕ) := R ⧸ (I ^ n)
abbrev ModuleQuot (n : ℕ) := N ⧸ (ModulePower R N I n)

def ringMk (n : ℕ) : R →ₐ[k] RingQuot R I n :=
  Ideal.Quotient.mkₐ k (I ^ n)

def moduleMk (n : ℕ) : N →ₗ[k] ModuleQuot R N I n :=
  (ModulePower R N I n).mkQ.restrictScalars k

theorem ringMk_surj (n : ℕ) : Function.Surjective (ringMk k R I n) :=
  Ideal.Quotient.mkₐ_surjective k (I ^ n)

theorem moduleMk_surj (n : ℕ) : Function.Surjective (moduleMk k R N I n) :=
  (ModulePower R N I n).mkQ_surjective

/-- The genuine quotient action is compatible with the two quotient
projection maps. -/
theorem mk_action (n : ℕ) (r : R) (x : N) :
    moduleMk k R N I n (r • x) = ringMk k R I n r • moduleMk k R N I n x :=
  (Module.Quotient.mk_smul_mk (M:=N) (I:=I^n) r x).symm

/-- The base-field scalar tower descends; check on representatives
rather than adding a compatibility axiom to the stage. -/
instance quotientScalarTower (n : ℕ) :
    IsScalarTower k (RingQuot R I n) (ModuleQuot R N I n) where
  smul_assoc c r x := by
    obtain ⟨r,rfl⟩ := ringMk_surj k R I n r
    obtain ⟨x,rfl⟩ := moduleMk_surj k R N I n x
    have hc : c • ringMk k R I n r = ringMk k R I n (c • r) :=
      (map_smul (ringMk k R I n).toLinearMap c r).symm
    rw [hc,← mk_action,← mk_action,← map_smul,smul_assoc]

def stage (n : ℕ) : Stage k where
  ring := RingQuot R I n
  carrier := ModuleQuot R N I n

def base : Stage k where
  ring := R
  carrier := N

def ringDown {m n : ℕ} (h : m ≤ n) :
    RingQuot R I n →ₐ[k] RingQuot R I m :=
  Ideal.Quotient.factorₐ k (Ideal.pow_le_pow_right h)

def moduleDown {m n : ℕ} (h : m ≤ n) :
    ModuleQuot R N I n →ₗ[k] ModuleQuot R N I m :=
  (Submodule.factorPow I N h).restrictScalars k

@[simp] theorem ringDown_mk {m n : ℕ} (h : m ≤ n) (r : R) :
    ringDown k R I h (ringMk k R I n r) = ringMk k R I m r := rfl

@[simp] theorem moduleDown_mk {m n : ℕ} (h : m ≤ n) (x : N) :
    moduleDown k R N I h (moduleMk k R N I n x) = moduleMk k R N I m x := rfl

@[simp] theorem ringDown_one {m n : ℕ} (h : m ≤ n) : ringDown k R I h 1 = 1 :=
  map_one _

theorem down_action {m n : ℕ} (h : m ≤ n) (r : RingQuot R I n) (x : ModuleQuot R N I n) :
    moduleDown k R N I h (r • x) = ringDown k R I h r • moduleDown k R N I h x := by
  obtain ⟨r,rfl⟩ := ringMk_surj k R I n r
  obtain ⟨x,rfl⟩ := moduleMk_surj k R N I n x
  rw [← mk_action,moduleDown_mk,ringDown_mk,moduleDown_mk,mk_action]

def down {m n : ℕ} (h : m ≤ n) :
    Arrow k (RingQuot R I n) (RingQuot R I m) (ModuleQuot R N I n) (ModuleQuot R N I m) where
  alg := ringDown k R I h
  mod := moduleDown k R N I h
  action := down_action k R N I h

/-- The actual adic tower, with trivial index 0 retained. -/
def adicTower : Tower k where
  stage := stage k R N I
  down i := down k R N I (Nat.le_succ i)

def quotientArrow (i : ℕ) : Arrow k R (RingQuot R I i) N (ModuleQuot R N I i) where
  alg := ringMk k R I i
  mod := moduleMk k R N I i
  action := mk_action k R N I i

def fromBase : (adicTower k R N I).From (base k R N) where
  leg := quotientArrow k R N I
  ring _ _ := rfl
  module _ _ := rfl

abbrev Complete (n : ℕ) := (adicTower k R N I).Limit n

/-- Reduce every slot of the ordinary tensor to its actual adic quotient. -/
def compare (n : ℕ) : Term k R N n →ₗ[k] Complete k R N I n :=
  Tower.comparison (fromBase k R N I) n

theorem compare_d (n : ℕ) (x : Term k R N (n+1)) :
    compare k R N I n (D k R N n x) =
      (adicTower k R N I).dLimit n (compare k R N I (n+1) x) :=
  Tower.comparison_D (fromBase k R N I) n x

theorem compare_s (n : ℕ) (x : Term k R N n) :
    compare k R N I (n+1) (S k R N n x) =
      (adicTower k R N I).sLimit n (compare k R N I n x) :=
  Tower.comparison_S (fromBase k R N I) n x

theorem compare_aug_component (x : N) (n : ℕ) :
    (compare k R N I 0 x).val n = moduleMk k R N I n x := rfl


/-- Adjacent compatibility in the bar tower implies compatibility
with every reduction, as used by mathlib's native adic completion. -/
theorem all_coordinates (x : Complete k R N I 0) {m n : ℕ} (h : m ≤ n) :
    Submodule.factorPow I N h (x.val n) = x.val m := by
  induction h with
  | refl =>
    obtain ⟨a,ha⟩ := (ModulePower R N I m).mkQ_surjective (x.val m)
    rw [← ha]
    rfl
  | @step n hn ih =>
    have hstep := x.property n
    change Submodule.factorPowSucc I N n (x.val (n+1)) = x.val n at hstep
    change Submodule.factor (Submodule.pow_smul_top_le I N (Nat.le.step hn)) (x.val (n+1)) = x.val m
    rw [← Submodule.factor_comp_apply (Submodule.pow_smul_top_le I N (Nat.le_succ n))
      (Submodule.pow_smul_top_le I N hn)]
    change Submodule.factorPow I N hn (Submodule.factorPowSucc I N n (x.val (n+1))) = _
    rw [hstep,ih]

/-- At the augmentation, the tower is the genuine adic completion of
N, not a tensor-completion identification in the positive bar terms. -/
def augmentationToAdic : Complete k R N I 0 ≃ₗ[k] AdicCompletion I N where
  toFun x := ⟨x.val,fun h => all_coordinates k R N I x h⟩
  invFun x := ⟨x.val,fun i => x.property (Nat.le_succ i)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem augmentation_native_of (x : N) :
    augmentationToAdic k R N I (compare k R N I 0 x) = AdicCompletion.of I N x :=
  Subtype.ext rfl

/-- As an actual statement about the projection kernel, the pullback
of the n-th adic jet on the completed augmentation is I^n N. -/
theorem augmentation_zero_iff (n : ℕ) (x : N) :
    (compare k R N I 0 x).val n = 0 ↔ x ∈ ModulePower R N I n :=
  Submodule.Quotient.mk_eq_zero _

theorem native_of_bijective [IsAdicComplete I N] :
    Function.Bijective (AdicCompletion.of I N) := by
  constructor
  · intro x y h
    apply (IsHausdorff.eq_iff_smodEq (I:=I)).mpr
    intro n
    exact congrArg (fun q : AdicCompletion I N => q.val n) h
  · intro y
    choose r hr using fun n => (ModulePower R N I n).mkQ_surjective (y.val n)
    have hc : ∀ {m n : ℕ}, m ≤ n → r m ≡ r n [SMOD (I ^ m • ⊤ : Submodule R N)] := by
      intro m n h
      change (ModulePower R N I m).mkQ (r m) = (ModulePower R N I m).mkQ (r n)
      rw [hr m]
      have h' := y.property h
      rw [← hr n] at h'
      exact h'.symm
    obtain ⟨x,hx⟩ := IsPrecomplete.prec (I:=I) (M:=N) inferInstance hc
    refine ⟨x,AdicCompletion.ext ?_⟩
    intro n
    have e : (ModulePower R N I n).mkQ x = (ModulePower R N I n).mkQ (r n) := (hx n).symm
    exact e.trans (hr n)

/-- With the actual completeness hypothesis, the comparison at the
augmentation is the canonical isomorphism and so can be read as the
identity on N. -/
def completeAugmentation [IsAdicComplete I N] : N ≃ₗ[k] Complete k R N I 0 :=
  LinearEquiv.ofBijective (compare k R N I 0) (by
    refine ⟨?_,?_⟩
    · intro x y hxy
      apply (native_of_bijective R N I).1
      rw [← augmentation_native_of k R N I x,← augmentation_native_of k R N I y,hxy]
    · intro y
      obtain ⟨x,hx⟩ := (native_of_bijective R N I).2 (augmentationToAdic k R N I y)
      refine ⟨x,(augmentationToAdic k R N I).injective ?_⟩
      rwa [augmentation_native_of])

def completedAug [IsAdicComplete I N] :
    Complete k R N I 1 →ₗ[k] N :=
  (completeAugmentation k R N I).symm.toLinearMap.comp ((adicTower k R N I).dLimit 0)

theorem compare_augmentation_square [IsAdicComplete I N] (x : Term k R N 1) :
    completedAug k R N I (compare k R N I 1 x) = D k R N 0 x := by
  change (completeAugmentation k R N I).symm
    ((adicTower k R N I).dLimit 0 (compare k R N I 1 x)) = _
  rw [← compare_d]
  exact (completeAugmentation k R N I).symm_apply_apply _


theorem completedAug_onto [IsAdicComplete I N] :
    Function.Surjective (completedAug k R N I) :=
  (completeAugmentation k R N I).symm.surjective.comp (adicTower k R N I).limit_augmentation_onto

theorem completedAug_exact [IsAdicComplete I N] :
    Function.Exact ((adicTower k R N I).dLimit 1) (completedAug k R N I) := by
  intro z
  constructor
  · intro hz
    apply ((adicTower k R N I).limit_exact_pair 0 z).mp
    apply (completeAugmentation k R N I).symm.injective
    change completedAug k R N I z = _
    rw [hz,map_zero]
  · rintro ⟨x,rfl⟩
    rw [completedAug,LinearMap.comp_apply,(adicTower k R N I).dLimit_sq,map_zero]

#print axioms mk_action
#print axioms quotientScalarTower
#print axioms down_action
#print axioms adicTower
#print axioms compare_d
#print axioms all_coordinates
#print axioms augmentationToAdic
#print axioms native_of_bijective
#print axioms completeAugmentation
#print axioms compare_augmentation_square
#print axioms completedAug_exact

end HigherReconstruction.CompletedBarAdicTower
