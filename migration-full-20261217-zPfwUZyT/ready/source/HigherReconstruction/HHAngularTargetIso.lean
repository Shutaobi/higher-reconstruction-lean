import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry
import HigherReconstruction.HHAngularTargetDifferential
import HigherReconstruction.DiagonalNormalCutApi
import HigherReconstruction.DiagonalNormalInputRange
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

/-! Finite assembly per word length. No finite bound on the number
of active lengths is imposed. A coefficient sees exactly one slice. -/
abbrev Target (k I : Type) [Field k] [CharZero k] [Fintype I] [DecidableEq I] (M r d : ℤ) :=
  (α : ℤ) → ↥(Cut.targetPart k I α (Cut.allowed M r α) d)

variable {M r d : ℤ}

def gather (M r d : ℤ) : Target k I M r d →ₗ[k] Forms k I d where
  toFun f n := ∑ α ∈ possible I n, (f α).val n
  map_add' f g := by
    funext n
    simp only [Pi.add_apply,Submodule.coe_add,Finset.sum_add_distrib]
  map_smul' t f := by
    funext n
    simp only [Pi.smul_apply,Submodule.coe_smul,Finset.smul_sum,RingHom.id_apply]

theorem gather_at (f : Target k I M r d) (n : ℕ) :
    gather M r d f n = ∑ α ∈ possible I n, (f α).val n := rfl

theorem gather_any (f : Target k I M r d) {s : Finset ℤ} (h : possible I n ⊆ s) :
    gather M r d f n = ∑ α ∈ s, (f α).val n := by
  rw [gather_at]
  exact Finset.sum_subset h fun α _ ha => by
    by_contra ne
    exact ha (change_bound (f α).property.1 ne)

theorem gather_eval (f : Target k I M r d) (n : ℕ) (x : Outer k (Exterior k I) n) :
    (gather M r d f n).val x = ∑ α ∈ possible I n, ((f α).val n).val x := by
  rw [gather_at,Submodule.coe_sum,LinearMap.sum_apply]

theorem possible_succ (I : Type) [Fintype I] (n : ℕ) :
    possible I n ⊆ possible I (n+1) := by
  intro α ha
  rw [mem_possible] at ha ⊢
  rw [Nat.cast_succ,mul_add,mul_one]
  omega

theorem gather_diff (f : Target k I M r d) :
    gather M r (d+1) ((Cut.tailTarget k I M r).d d f) = (ordinaryHH k I).d d (gather M r d f) := by
  apply Complex.ext
  intro n x
  rw [gather_eval]
  cases n with
  | zero => exact Finset.sum_eq_zero (fun _ _ => rfl)
  | succ n =>
    change (∑ α ∈ possible I (n+1), parity k (d+1) •
      ((f α).val n).val (delta (evenBar k I).sign n x)) = parity k (d+1) •
      (gather M r d f n).val (delta (evenBar k I).sign n x)
    rw [gather_any f (possible_succ I n),Submodule.coe_sum,LinearMap.sum_apply,Finset.smul_sum]

theorem slice_entry (f : Target k I M r d) (α : ℤ) :
    Slice P (letters P d (f α).val).val α :=
  (change_iff P d (readLarge (regular (evenBar k I)) d (f α).val) α).mp
    ((Cut.targetPart_iff (f α).val).mp (f α).property).1

theorem entry_zero (f : Target k I M r d) (w : List (Atom P)) (z : Atom P) (α : ℤ)
    (h : α ≠ Taylor.changeExt P w z) : (letters P d (f α).val).val w z = 0 := by
  by_contra ne
  exact h (slice_entry P f α w z (Finsupp.mem_support_iff.mpr ne)).symm

theorem gather_entry (f : Target k I M r d) (w : List (Atom P)) (z : Atom P) :
    (letters P d (gather M r d f)).val w z =
      (letters P d (f (Taylor.changeExt P w z)).val).val w z := by
  induction w using List.ofFnRec with
  | h n v =>
    let α := Taylor.changeExt P (List.ofFn v) z
    rw [letters_at,gather_eval,map_sum,Finsupp.finset_sum_apply]
    rw [letters_at P (f (Taylor.changeExt P (List.ofFn v) z)).val v]
    refine Finset.sum_eq_single α ?_ ?_
    · intro β _ ne
      change P.basic.repr (((f β).val n).val (outer 1 (letterTensor (P.basic ∘ v)) 1)) z = 0
      rw [← letters_at P (f β).val v]
      exact entry_zero P f _ _ _ ne
    · intro h
      have e : (f α).val n = 0 := by
        by_contra ne
        exact h (change_bound (f α).property.1 ne)
      rw [e,Submodule.coe_zero,LinearMap.zero_apply,map_zero,Finsupp.zero_apply]

#print axioms gather_diff
#print axioms gather_entry
end HigherReconstruction.ContactFormal.HKR.CF.Array
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

/-! The arity mask is exactly the weight filtration after fixing
suspended degree. No hypothesis on M, and no finiteness on arity. -/

variable {M r d : ℤ}

theorem weight_formula {a : Arrays P} (h : ArrayGraded (wt false P.g) (d-1) a)
    (w : List (Atom P)) (z : Atom P) (hz : z ∈ (a w).support) (M : ℤ) :
    Taylor.weight P M false w z = -M * (d - (w.length:ℤ)) + Taylor.changeExt P w z := by
  rw [Taylor.weight,change_of_grade P h hz,sub_add_cancel]

theorem entry_forbidden (f : Target k I M r d) (α : ℤ)
    (w : List (Atom P)) (h : d - (w.length:ℤ) ∉ Cut.allowed M r α) :
    (letters P d (f α).val).val w = 0 := by
  induction w using List.ofFnRec with
  | h n v =>
    rw [List.length_ofFn] at h
    have e : (f α).val n = 0 := (f α).property.2 n h
    rw [letters_at,e,Submodule.coe_zero,LinearMap.zero_apply,map_zero]

theorem gathered_tail (f : Target k I M r d) :
    (letters P d (gather M r d f)).val ∈ tail P .even M r (d-1) := by
  apply (tail_iff P).mpr
  refine ⟨(letters P d _).property,?_⟩
  intro w z hz
  change r ≤ Taylor.weight P M false w z
  rw [weight_formula P (letters P d (gather M r d f)).property.2 w z hz]
  by_contra h
  apply Finsupp.mem_support_iff.mp hz
  rw [gather_entry,entry_forbidden P f _ w h,Finsupp.zero_apply]

def packed (M r d : ℤ) : Target k I M r d →ₗ[k] tail P .even M r (d-1) where
  toFun f := ⟨(letters P d (gather M r d f)).val,gathered_tail P f⟩
  map_add' f g := by
    apply Subtype.ext
    change (letters P d (gather M r d (f+g))).val = _
    rw [map_add,map_add];rfl
  map_smul' t f := by
    apply Subtype.ext
    change (letters P d (gather M r d (t • f))).val = _
    rw [map_smul,map_smul];rfl

theorem packed_at (f : Target k I M r d) (w : List (Atom P)) (z : Atom P) :
    (packed P M r d f).val w z = (letters P d (f (Taylor.changeExt P w z)).val).val w z :=
  gather_entry P f w z

theorem packed_inj (M r d : ℤ) : Function.Injective (packed P M r d) := by
  intro f g h
  funext α
  apply Subtype.ext
  apply (letters P d).injective
  apply Subtype.ext
  funext w
  apply Finsupp.ext
  intro z
  by_cases e : α = Taylor.changeExt P w z
  · subst α
    rw [← packed_at,← packed_at,h]
  · rw [entry_zero P f _ _ _ e,entry_zero P g _ _ _ e]

def select (a : Arrays P) (α : ℤ) : Arrays P :=
  fun w => (a w).filter (fun z => Taylor.changeExt P w z = α)

theorem select_support (a : Arrays P) (α : ℤ) (w : List (Atom P)) (z : Atom P) :
    z ∈ (select P a α w).support ↔ z ∈ (a w).support ∧ Taylor.changeExt P w z = α := by
  rw [select,Finsupp.support_filter,Finset.mem_filter]

theorem select_mem (a : tail P .even M r (d-1)) (α : ℤ) :
    select P a.val α ∈ Taylor.evenC P (d-1) := by
  constructor
  · intro w hw
    rw [select,(tail_norm P a.property) w hw,Finsupp.filter_zero]
  · intro w z hz
    exact tail_grade P a.property w z ((select_support P _ _ _ _).mp hz).1

def selected (a : tail P .even M r (d-1)) (α : ℤ) : Forms k I d :=
  (letters P d).symm ⟨select P a.val α,select_mem P (d:=d) a α⟩

theorem selected_array (a : tail P .even M r (d-1)) (α : ℤ) :
    (letters P d (selected P (d:=d) a α)).val = select P a.val α := by
  rw [selected,LinearEquiv.apply_symm_apply]

theorem selected_mem (a : tail P .even M r (d-1)) (α : ℤ) :
    selected P (d:=d) a α ∈ Cut.targetPart k I α (Cut.allowed M r α) d := by
  rw [Cut.targetPart_iff]
  constructor
  · apply (change_iff P d (readLarge (regular (evenBar k I)) d (selected P (d:=d) a α)) α).mpr
    change Slice P (letters P d (selected P (d:=d) a α)).val α
    rw [selected_array]
    intro w z hz
    exact ((select_support P _ _ _ _).mp hz).2
  · intro n hn
    apply Subtype.ext
    apply eval_ext P
    intro v
    apply P.basic.repr.injective
    rw [Submodule.coe_zero,LinearMap.zero_apply,map_zero,readLarge_at,← letters_at P (selected P (d:=d) a α) v,
      selected_array]
    apply Finsupp.ext
    intro z
    by_contra ne
    have t := (select_support P a.val α (List.ofFn v) z).mp (Finsupp.mem_support_iff.mpr ne)
    have u := ((tail_iff P).mp a.property).2 _ z t.1
    change r ≤ Taylor.weight P M false (List.ofFn v) z at u
    rw [weight_formula P (tail_grade P a.property) _ z t.1,t.2,List.length_ofFn] at u
    exact hn u

theorem packed_surj (M r d : ℤ) : Function.Surjective (packed P M r d) := by
  intro a
  let f : Target k I M r d := fun α => ⟨selected P (d:=d) a α,selected_mem P (d:=d) a α⟩
  refine ⟨f,Subtype.ext ?_⟩
  funext w
  apply Finsupp.ext
  intro z
  rw [packed_at]
  change (letters P d (selected P (d:=d) a (Taylor.changeExt P w z))).val w z = _
  rw [selected_array,select,Finsupp.filter_apply,if_pos rfl]

#print axioms weight_formula
#print axioms gathered_tail
#print axioms packed_inj
#print axioms selected_mem
#print axioms packed_surj
end HigherReconstruction.ContactFormal.HKR.CF.Array
end

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Array
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [Fintype I] [DecidableEq I] {n : ℕ}
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.ContactFormal.BarAdjacent HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.Characteristic (ArrayGraded)
open HigherReconstruction.OddRoof HigherReconstruction.ContactFormal
open scoped Classical
variable (P : Palette k I)

/-! Shift to the Taylor convention by the single sign (−1)^d.
It is +1 on the actual degree-two Maurer–Cartan tangent. -/
variable {M r d : ℤ}

def signedIso (M r d : ℤ) :
    (Cut.tailTarget k I M r).X d ≃ₗ[k] tail P .even M r (d-1) where
  toFun f := koszulSign k d • packed P M r d f
  invFun a := koszulSign k d •
    (LinearEquiv.ofBijective (packed P M r d) ⟨packed_inj P M r d,packed_surj P M r d⟩).symm a
  left_inv f := by
    let e := LinearEquiv.ofBijective (packed P M r d) ⟨packed_inj P M r d,packed_surj P M r d⟩
    change koszulSign k d • (e.symm (koszulSign k d • e f)) = f
    rw [map_smul,LinearEquiv.symm_apply_apply]
    exact sign_smul_involutive (k:=k) d (f : Target k I M r d)
  right_inv a := by
    let e := LinearEquiv.ofBijective (packed P M r d) ⟨packed_inj P M r d,packed_surj P M r d⟩
    change koszulSign k d • (e (koszulSign k d • e.symm a)) = a
    rw [map_smul,LinearEquiv.apply_symm_apply]
    exact sign_smul_involutive (k:=k) d a
  map_add' f g := by
    exact (congrArg (fun y => koszulSign k d • y) ((packed P M r d).map_add f g)).trans
      (smul_add _ _ _)
  map_smul' t f := by
    change koszulSign k d • packed P M r d (t • f) = _
    rw [map_smul,smul_comm]
    rfl

theorem signedIso_at (M r d : ℤ) (f : (Cut.tailTarget k I M r).X d)
    (w : Fin n → Atom P) (z : Atom P) :
    (signedIso P M r d f).val (List.ofFn w) z =
      koszulSign k d * P.basic.repr
        ((readLarge (regular (evenBar k I)) d
          (f (Taylor.changeExt P (List.ofFn w) z)).val n).val
          (letterTensor (P.basic ∘ w))) z := by
  change (koszulSign k d • (packed P M r d f).val) (List.ofFn w) z = _
  rw [Pi.smul_apply,Finsupp.smul_apply,smul_eq_mul,packed_at,letters_at]
  rfl

theorem signedIso_diff (M r d : ℤ) (f : (Cut.tailTarget k I M r).X d) :
    (signedIso P M r (d+1) ((Cut.tailTarget k I M r).d d f)).val =
      dAt P .even (d-1) (signedIso P M r d f).val := by
  change koszulSign k (d+1) •
    (letters P (d+1) (gather M r (d+1) ((Cut.tailTarget k I M r).d d f))).val =
    dAt P .even (d-1) (koszulSign k d • (letters P d (gather M r d f)).val)
  rw [gather_diff,letters_diff,← neg_sign,neg_smul,smul_neg,neg_neg,map_smul]

theorem signedIso_two (M r : ℤ) (f : (Cut.tailTarget k I M r).X 2)
    (w : Fin n → Atom P) (z : Atom P) :
    (signedIso P M r 2 f).val (List.ofFn w) z =
      P.basic.repr ((readLarge (regular (evenBar k I)) 2
        (f (Taylor.changeExt P (List.ofFn w) z)).val n).val (letterTensor (P.basic ∘ w))) z := by
  rw [signedIso_at,show koszulSign k 2 = 1 by simp [koszulSign],one_mul]

#print axioms signedIso
#print axioms signedIso_at
#print axioms signedIso_diff
#print axioms signedIso_two
end HigherReconstruction.ContactFormal.HKR.CF.Array
end
