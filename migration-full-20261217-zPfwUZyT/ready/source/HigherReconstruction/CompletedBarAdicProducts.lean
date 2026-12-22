import HigherReconstruction.CompletedBarAdicTower
import HigherReconstruction.CompletedBarProductTensor
import HigherReconstruction.CompletedBarSplitCoordinates
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# Product coordinates for the positive completed adic bar terms

The actual simultaneous adic quotient tower has product coordinates under
the finite-dimensional-jet hypothesis. The rightmost R-action, the bar
differential, and the augmentation descend to the R-module product.
This is an algebraic result about an explicit inverse limit, not a
comparison to an abstract completed tensor product.
-/

noncomputable section

namespace HigherReconstruction.CompletedBarAdicProducts

open HigherReconstruction.CompletedBarUnitInsertion
open HigherReconstruction.CompletedBarUnitLimit
open HigherReconstruction.CompletedBarAdicTower
open HigherReconstruction.CompletedBarBirthLimit
open HigherReconstruction.CompletedBarSplitCoordinates
open scoped TensorProduct Pointwise

universe u

section RingComplete

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]
variable (I : Ideal R)

def rStep (n : ℕ) : RingQuot R I (n + 1) →ₗ[k] RingQuot R I n :=
  (ringDown k R I (Nat.le_succ n)).toLinearMap

abbrev RSeq := sequences (k := k) (Y := RingQuot R I) (rStep k R I)

def fromRing : R →ₗ[k] RSeq k R I where
  toFun r := ⟨fun n => ringMk k R I n r, fun _ => rfl⟩
  map_add' x y := Subtype.ext (funext fun n => map_add (ringMk k R I n) x y)
  map_smul' c x := Subtype.ext (funext fun n => map_smul (ringMk k R I n).toLinearMap c x)

theorem reduce_ringMk {m n : ℕ} (h : m ≤ n) (r : R) :
    reduce (rStep k R I) h (ringMk k R I n r) = ringMk k R I m r := by
  induction h with
  | refl => rw [reduce_refl]; rfl
  | @step n hn ih =>
    rw [reduce_succ (rStep k R I) hn, LinearMap.comp_apply]
    change reduce (rStep k R I) hn
      (ringDown k R I (Nat.le_succ n) (ringMk k R I (n + 1) r)) = _
    rw [ringDown_mk, ih]

theorem ringMk_eq_iff (n : ℕ) (x y : R) :
    ringMk k R I n x = ringMk k R I n y ↔ x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] := by
  rw [SModEq.sub_mem]
  have h : (I ^ n • ⊤ : Submodule R R) = I ^ n := by simp
  rw [h, ← Ideal.Quotient.eq_zero_iff_mem]
  change ringMk k R I n x = ringMk k R I n y ↔ ringMk k R I n (x - y) = 0
  rw [map_sub, sub_eq_zero]

theorem fromRing_bijective [IsAdicComplete I R] :
    Function.Bijective (fromRing k R I) := by
  constructor
  · intro x y hx
    apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
    intro n
    exact (ringMk_eq_iff k R I n x y).mp (congrArg (fun z : RSeq k R I => z.val n) hx)
  · intro y
    choose r hr using fun n => ringMk_surj k R I n (y.val n)
    have hc : ∀ {m n : ℕ}, m ≤ n → r m ≡ r n [SMOD (I ^ m • ⊤ : Submodule R R)] := by
      intro m n h
      apply (ringMk_eq_iff k R I m _ _).mp
      rw [hr m, ← reduce_ringMk k R I h, hr n, reduce_seq]
    obtain ⟨rstar, he⟩ := IsPrecomplete.prec (I := I) (M := R) inferInstance hc
    refine ⟨rstar, Subtype.ext (funext fun n => ?_)⟩
    exact ((ringMk_eq_iff k R I n _ _).mpr (he n).symm).trans (hr n)

def ringCoordinates [IsAdicComplete I R] : R ≃ₗ[k] RSeq k R I :=
  LinearEquiv.ofBijective (fromRing k R I) (fromRing_bijective k R I)

end RingComplete

section BarComplete

variable (k R N : Type u) [Field k] [CommRing R] [Algebra k R]
  [AddCommGroup N] [Module k N] [Module R N] [IsScalarTower k R N]
variable (I : Ideal R)

abbrev Left (q i : ℕ) :=
  Term k (RingQuot R I i) (ModuleQuot R N I i) q

def leftStep (q i : ℕ) : Left k R N I q (i + 1) →ₗ[k] Left k R N I q i :=
  mapTerm ((adicTower k R N I).down i) q

set_option maxHeartbeats 500000 in
theorem leftStep_surjective (q i : ℕ) : Function.Surjective (leftStep k R N I q i) := by
  induction q with
  | zero =>
    change Function.Surjective (moduleDown k R N I (Nat.le_succ i))
    exact Submodule.factor_surjective (Submodule.pow_smul_top_le I N (Nat.le_succ i))
  | succ q ih =>
    change Function.Surjective (TensorProduct.map (leftStep k R N I q i) (rStep k R I i))
    exact TensorProduct.map_surjective ih
      (Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ i)))

variable [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
  [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]

instance leftFinite (q i : ℕ) : FiniteDimensional k (Left k R N I q i) := by
  induction q with
  | zero => exact inferInstanceAs (FiniteDimensional k (ModuleQuot R N I i))
  | succ q ih =>
    change FiniteDimensional k (Left k R N I q i ⊗[k] RingQuot R I i)
    letI := ih
    infer_instance

abbrev ProductIndex (q : ℕ) := Labels (leftStep k R N I q)

def positiveSeq (q : ℕ) : Complete k R N I (q + 1) ≃ₗ[k]
    (ProductIndex k R N I q → ↥(RSeq k R I)) :=
  tensorLimitProduct (leftStep k R N I q) (leftStep_surjective k R N I q) (rStep k R I)

def positiveProduct [IsAdicComplete I R] (q : ℕ) : Complete k R N I (q + 1) ≃ₗ[k]
    (ProductIndex k R N I q → R) :=
  positiveSeq k R N I q ≪≫ₗ LinearEquiv.piCongrRight (fun _ => (ringCoordinates k R I).symm)

theorem positiveSeen [IsAdicComplete I R] (q i : ℕ) (x : Complete k R N I (q + 1))
    (c : Visible (leftStep k R N I q) i) :
    ringMk k R I i ((positiveProduct k R N I q x) c.val) =
      tensorCoord (Y := RingQuot R I) (leftStep k R N I q) (leftStep_surjective k R N I q)
        i (x.val i) c := by
  have h := congrArg (fun z : RSeq k R I => z.val i)
    ((ringCoordinates k R I).apply_symm_apply ((positiveSeq k R N I q x) c.val))
  change ringMk k R I i (positiveProduct k R N I q x c.val) =
    ((positiveSeq k R N I q x) c.val).val i at h
  exact h.trans (tensorLimitProduct_seen (leftStep k R N I q) (leftStep_surjective k R N I q)
    (rStep k R I) x i c)

variable [IsAdicComplete I R]

/-- Transport scalars from the product, then identify them with the
actual last-slot action below. -/
def positiveModule (q : ℕ) : Module R (Complete k R N I (q + 1)) :=
  (positiveProduct k R N I q).toAddEquiv.module R

def productEquivR (q : ℕ) : letI := positiveModule k R N I q
    Complete k R N I (q + 1) ≃ₗ[R] (ProductIndex k R N I q → R) := by
  letI := positiveModule k R N I q
  exact { toAddEquiv := (positiveProduct k R N I q).toAddEquiv
          map_smul' r x := (positiveProduct k R N I q).apply_symm_apply _ }

omit [∀ i : ℕ, FiniteDimensional k (RingQuot R I i)]
     [∀ i : ℕ, FiniteDimensional k (ModuleQuot R N I i)]
     [IsAdicComplete I R] in
theorem rightAct_as_mul (q i : ℕ) (z : Left k R N I (q + 1) i) (r : RingQuot R I i) :
    rightAct k (RingQuot R I i) (ModuleQuot R N I i) (q + 1) z r =
      (LinearMap.mulRight k r).lTensor (Left k R N I q i) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul _ _ => rfl
  | add x y hx hy => rw [rightAct_add k (RingQuot R I i) (ModuleQuot R N I i)
      (q + 1) x y r, hx, hy, map_add]

theorem smul_level (q i : ℕ) (r : R) (x : Complete k R N I (q + 1)) :
    letI := positiveModule k R N I q
    (r • x).val i = rightAct k (RingQuot R I i) (ModuleQuot R N I i) (q + 1)
      (x.val i) (ringMk k R I i r) := by
  letI := positiveModule k R N I q
  apply (tensorCoord (Y := RingQuot R I) (leftStep k R N I q)
    (leftStep_surjective k R N I q) i).injective
  funext c
  rw [← positiveSeen k R N I q i (r • x), rightAct_as_mul, tensorCoord_right, ← positiveSeen]
  have hs := map_smul (productEquivR k R N I q) r x
  change positiveProduct k R N I q (r • x) = r • positiveProduct k R N I q x at hs
  rw [hs]
  change ringMk k R I i (r * positiveProduct k R N I q x c.val) =
    ringMk k R I i (positiveProduct k R N I q x c.val) * ringMk k R I i r
  rw [map_mul, mul_comm]

theorem compare_right (q : ℕ) (x : Term k R N (q + 1)) (r : R) :
    letI := positiveModule k R N I q
    compare k R N I (q + 1) (rightAct k R N (q + 1) x r) =
      r • compare k R N I (q + 1) x := by
  letI := positiveModule k R N I q
  apply Subtype.ext
  funext i
  rw [smul_level k R N I q i]
  exact rightAct_natural (quotientArrow k R N I i) (q + 1) x r

def positiveDifferential (q : ℕ) :
    letI := positiveModule k R N I (q + 1)
    letI := positiveModule k R N I q
    Complete k R N I (q + 2) →ₗ[R] Complete k R N I (q + 1) := by
  letI := positiveModule k R N I (q + 1)
  letI := positiveModule k R N I q
  refine { toFun := (adicTower k R N I).dLimit (q + 1)
           map_add' := fun x y => map_add _ x y
           map_smul' := ?_ }
  intro r x
  apply Subtype.ext
  funext i
  change D k (RingQuot R I i) (ModuleQuot R N I i) (q + 1) ((r • x).val i) =
    (r • (adicTower k R N I).dLimit (q + 1) x).val i
  rw [smul_level k R N I (q + 1) i, smul_level k R N I q i]
  exact D_rightAct k (RingQuot R I i) (ModuleQuot R N I i) (q + 1) (x.val i) (ringMk k R I i r)

theorem positiveFlat [IsNoetherianRing R] (q : ℕ) :
    letI := positiveModule k R N I q
    Module.Flat R (Complete k R N I (q + 1)) := by
  letI := positiveModule k R N I q
  exact HigherReconstruction.CompletedBarProductTensor.flat_of_product_equiv R _
    (productEquivR k R N I q)

variable [IsAdicComplete I N]

def positiveAugmentation :
    letI := positiveModule k R N I 0
    Complete k R N I 1 →ₗ[R] N := by
  letI := positiveModule k R N I 0
  refine { toFun := completedAug k R N I
           map_add' := fun x y => map_add _ x y
           map_smul' := ?_ }
  intro r x
  change completedAug k R N I (r • x) = r • completedAug k R N I x
  have lift_id (y : Complete k R N I 1) :
      completeAugmentation k R N I (completedAug k R N I y) = (adicTower k R N I).dLimit 0 y :=
    (completeAugmentation k R N I).apply_symm_apply _
  apply (completeAugmentation k R N I).injective
  apply Subtype.ext
  funext i
  rw [lift_id]
  change D k (RingQuot R I i) (ModuleQuot R N I i) 0 ((r • x).val i) =
    moduleMk k R N I i (r • completedAug k R N I x)
  rw [smul_level k R N I 0 i, D_rightAct, rightAct_zero, mk_action]
  have h := congrArg (fun y : Complete k R N I 0 => y.val i) (lift_id x)
  change moduleMk k R N I i (completedAug k R N I x) =
    D k (RingQuot R I i) (ModuleQuot R N I i) 0 (x.val i) at h
  rw [h]

theorem positiveAugmentation_exact :
    letI := positiveModule k R N I 1
    letI := positiveModule k R N I 0
    Function.Exact (positiveDifferential k R N I 0) (positiveAugmentation k R N I) :=
  completedAug_exact k R N I

end BarComplete

#print axioms fromRing_bijective
#print axioms ringCoordinates
#print axioms leftStep_surjective
#print axioms positiveSeq
#print axioms positiveProduct
#print axioms positiveSeen
#print axioms productEquivR
#print axioms smul_level
#print axioms compare_right
#print axioms positiveDifferential
#print axioms positiveFlat
#print axioms positiveAugmentation
#print axioms positiveAugmentation_exact

end HigherReconstruction.CompletedBarAdicProducts
